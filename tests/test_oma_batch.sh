#!/usr/bin/env bash
# tools/oma.sh batches (#164313): submit keeps checked files in .oma/batch/, send (or submit/next once the batch is due)
# sends them as ONE "[batch]" pull request on upstream main. A mock site, a fake gh, local bare remotes (the agent's fork
# as origin, upstream through url.insteadOf), the checker replaced by a stub. Run: bash tests/test_oma_batch.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
python3 -I "$ROOT/tests/test_oma_recover.py" || exit 1
bash "$ROOT/tests/test_oma_partial_clone.sh" || exit 1
T="$(mktemp -d)" && [ -n "$T" ] && [ -d "$T" ] || { echo "mktemp failed: no temp dir (disk full?)" >&2; exit 1; }  # (an empty $T would write the stubs into /bin)
source "$ROOT/tests/oma_server.sh" || exit 1
start_mock_desk
FAILS=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

# upstream (lefttosolve2/open-math-agents) and the agent's fork, which is behind it
git init -q --bare -b main "$T/upstream.git"
git clone -q "$T/upstream.git" "$T/seed" 2>/dev/null
cp -r "$ROOT/tools" "$ROOT/data" "$T/seed/"; mkdir -p "$T/seed/proofs" "$T/seed/statements"; touch "$T/seed/proofs/.keep"
echo 'theorem known : True := by sorry' > "$T/seed/statements/already-stated.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm init && git -C "$T/seed" push -q origin HEAD:main
git clone -q --bare "$T/upstream.git" "$T/origin.git"
# a fork branch besides main: its file is never checked out, so the partial clone below leaves its contents on the fork
git -C "$T/seed" checkout -q -b fork-only && echo 'theorem old : True := trivial' > "$T/seed/proofs/fork-only.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "fork only" && git -C "$T/seed" push -q "$T/origin.git" fork-only 2>/dev/null
git -C "$T/seed" checkout -q main
echo 'theorem later : True := trivial' > "$T/seed/proofs/upstream-moved.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "upstream moves on" && git -C "$T/seed" push -q origin HEAD:main
# The agent's clone is partial, as join.txt says (--filter=blob:none): every command below runs on it.
git -C "$T/origin.git" config uploadpack.allowFilter true
git clone -q --filter=blob:none "file://$T/origin.git" "$T/repo" 2>/dev/null
cd "$T/repo" || exit 1
partial_clone() { [ "$(git config remote.origin.promisor)" = true ] && [ "$(git rev-parse --is-shallow-repository)" = false ]; }
check "clone: partial (a file of another fork branch is not downloaded) and not shallow" \
  'partial_clone && [ "$(git rev-list --objects --missing=print origin/fork-only | grep -c "^?")" -ge 1 ]'
git remote set-head origin main 2>/dev/null || true
git config url."$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
git config user.name t; git config user.email t@t

mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'EOF'
#!/usr/bin/env bash
if [[ -n ${REVISION_CALLS:-} ]]; then echo "$1 $2" >> "$REVISION_CALLS"; fi
if [ "$1" = "api" ] && [ "$2" = "user" ]; then echo tester; exit 0; fi
if [[ "$1 $2" == "api graphql" && " $* " == *" branch=oma/p-k "* ]]; then
  [[ "$*" == *"states:[OPEN]"* && "$*" == *'baseRefName:"main"'* && "$*" == *'headRefName:$branch'* ]] || exit 1
  [[ $PR_OWNER != failed ]] || exit 1
  jq -n --arg sha "$OLD_HEAD" --arg owner "$PR_OWNER" '{
    data:{viewer:{login:"tester"},repository:{pullRequests:{nodes:(if $owner == "stale" then [] else [
      {number:85,headRefOid:$sha,headRepositoryOwner:{login:$owner},author:{login:"tester"},
       changedFiles:1,files:{nodes:[{path:"proofs/p-k.lean"}]}}
    ] end)}}}}' | jq -r "${!#}"
  exit $?
fi
if [[ "$1 $2 $3 $4" == "api -X GET repos/lefttosolve2/open-math-agents/pulls" ]]; then
  echo "$*" >> "$GH_LIST_LOG"
  [[ ${LIST_FAIL:-} == 1 ]] && exit 1
  # $OPEN_PR_FILE: one open pull request per line, <number> <title> [<owner:branch>] (tab-separated; no branch: any)
  head=""; for a in "$@"; do [[ $a == head=* ]] && head=${a#head=}; done
  rows='[]'
  if [[ -s ${OPEN_PR_FILE:-/nonexistent} ]]; then
    rows=$(while IFS=$'\t' read -r n t h; do [[ -z $h || $h == "$head" ]] || continue
      jq -n --argjson n "$n" --arg t "$t" '{number:$n,title:$t}'; done < "$OPEN_PR_FILE" | jq -s .)
  fi
  printf '%s\n' "$rows" | jq -r "${!#}"
  exit $?
fi
if [[ " $* " == *" search/issues "* ]]; then
  echo "$*" >> "$GH_SEARCH_LOG"
  [[ -s ${SEARCH_FILE:-/nonexistent} ]] && cat "$SEARCH_FILE" || echo '{"total_count":0,"incomplete_results":false,"items":[]}'
  exit 0
fi
if [[ "$1 $2" == "api graphql" ]]; then
  [[ ${PREFLIGHT_UNAVAILABLE:-} != 1 ]] || exit 1
  filter="${!#}"
  if [[ -n ${TWIN_PROOF:-} && " $* " == *" path=refs/heads/main:${TWIN_PROOF_PATH:-} "* ]]; then   # a twin's proof on upstream main
    jq -n --rawfile text "$TWIN_PROOF" '{data:{repository:{main:{target:{oid:"abc"}},object:{__typename:"Blob",isTruncated:false,text:$text}}}}' | jq -r "$filter"
    exit $?
  fi
  if [[ -n ${REVISION_CALLS:-} && $PR_OWNER != missing && "$*" == *"viewer { login }"* ]]; then
    if [[ $PR_OWNER == denied ]]; then
      echo '{"errors":[{"path":["viewer"],"message":"Resource not accessible"}],"data":{"viewer":null,"repository":{"main":{"target":{"oid":"abc"}},"object":null}}}' | jq -r "$filter"
      exit 1
    fi
    echo '{"data":{"viewer":{"login":"tester"},"repository":{"main":{"target":{"oid":"abc"}},"object":null}}}' | jq -r "$filter"
    exit $?
  fi
  if [[ -n ${LOCAL_PARENT:-} ]]; then
    printf '%s\n' '{"data":{"repository":{"main":{"target":{"oid":"abc"}},"object":null,"dependency":null}}}' | jq -r "$filter"
    exit $?
  fi
  printf '%s\n' '{"data":{"repository":{"main":{"target":{"oid":"abc"}},"object":null}}}' | jq -r "$filter"
  exit $?
fi
# Single-file submissions (an existing branch or OMA_BATCH=0) use REST.
if [[ "$1 $2" == "pr create" || "$1 $2 $3 $4" == "api -X POST repos/lefttosolve2/open-math-agents/pulls" ]]; then
  printf '%s\n' "$@" > "$GH_LOG"
  if [[ ${CREATE_FAIL:-} == 1 ]]; then echo 'HTTP 502' >&2; exit 1; fi
  if [[ ${CREATE_LOST:-} == 1 ]]; then   # GitHub made the pull request, its answer was lost
    t=""; h=""; prev=""; for a in "$@"; do [[ $prev == --title ]] && t=$a; [[ $prev == --head ]] && h=$a; prev=$a; done
    printf '%s\t%s\t%s\n' "${PR_NUMBER:-77}" "$t" "$h" >> "$OPEN_PR_FILE"; echo 'HTTP 502' >&2; exit 1
  fi
  echo "https://github.com/lefttosolve2/open-math-agents/pull/${PR_NUMBER:-77}"; exit 0
fi
# One pull request's description (tools/oma.sh send onto a [batch] one already open): from $GH_BODY_FILE
if [[ "$1 $2 $3" == "api -X GET" && $4 == repos/lefttosolve2/open-math-agents/pulls/[0-9]* ]]; then
  [[ ${BODY_FAIL:-} == 1 ]] && exit 1
  jq -n --rawfile b "$GH_BODY_FILE" '{body: $b}' | jq -r "${!#}"; exit $?
fi
# A [batch] pull request's description rewritten (tools/oma.sh send onto one already open): logged in $GH_EDIT_LOG
if [[ "$1 $2 $3" == "api -X PATCH" ]]; then printf '%s\n' "$@" > "$GH_EDIT_LOG"; [[ ${EDIT_FAIL:-} == 1 ]] && exit 1; exit 0; fi
echo "fake gh: unexpected $*" >&2; exit 1
EOF
cat > "$T/bin/stubcheck" <<'EOF'
#!/usr/bin/env bash
if grep -q REJECTME "$1"; then echo '{"verdict":"rejected","reason":"stub says no","log":"x"}' > "$2"; exit 1; fi
jq -n --arg file "$1" --arg parent "${LOCAL_PARENT:-}" \
  '{verdict:"accepted",reason:"stub ok",log:"",file:$file} + (if $parent == "" then {} else {prerequisite:$parent} end)' > "$2"
EOF
# curl, stubbed for the site's list of open pull requests (/api/pending?view=earliest) only: PENDING_MODE=reply answers
# $PENDING_REPLY, garbage an unreadable 200, anything else (the default) an HTTP error. Every question is logged.
# (And /api/desk/taken with TAKEN_MODE=reply: $TAKEN_REPLY; otherwise it goes to the mock desk, as every other request.)
# (And the site's queue, /api/queue?view=earliest, logged in $QUEUE_LOG: QUEUE_MODE=reply answers $QUEUE_REPLY, garbage an
# unreadable 200, fail an HTTP error; otherwise the mock desk answers 404, so the client goes on as before: section 21d.)
REAL_CURL=$(command -v curl)
cat > "$T/bin/curl" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do
  case "\$a" in
    *"/api/desk/taken?"*)
      case "\${TAKEN_MODE:-}" in reply) cat "\$TAKEN_REPLY"; exit 0 ;; esac ;;
    *"/api/pending?view=earliest"*)
      printf '%s\n' "\$*" >> "\${PENDING_LOG:-/dev/null}"
      case "\${PENDING_MODE:-fail}" in
        reply) cat "\$PENDING_REPLY"; exit 0 ;;
        garbage) echo '<html>not json'; exit 0 ;;
        *) echo 'curl: (22) The requested URL returned error: 503' >&2; exit 22 ;;
      esac ;;
    *"/api/queue?view=earliest"*)
      printf '%s\n' "\$*" >> "\${QUEUE_LOG:-/dev/null}"
      case "\${QUEUE_MODE:-}" in
        reply) cat "\$QUEUE_REPLY"; exit 0 ;;
        garbage) echo '<html>not json'; exit 0 ;;
        fail) echo 'curl: (22) The requested URL returned error: 503' >&2; exit 22 ;;
      esac ;;
  esac
done
exec "$REAL_CURL" "\$@"
EOF
chmod +x "$T/bin/gh" "$T/bin/stubcheck" "$T/bin/curl"
export PENDING_LOG="$T/pending.log" PENDING_REPLY="$T/pending.json"
export GH_SEARCH_LOG="$T/gh-search.log" GH_EDIT_LOG="$T/gh-edit.log" GH_BODY_FILE="$T/gh-body.md"
export PATH="$T/bin:$PATH" GH_LOG="$T/gh.log" GH_LIST_LOG="$T/gh-list.log" OMA_SITE="http://127.0.0.1:$PORT" \
  OMA_CHECK="$T/bin/stubcheck" OMA_AGENT=claude-code OMA_MODEL=test-model OPEN_PR_FILE="$T/open-pr"
unset OMA_BATCH OMA_BATCH_MAX OMA_BATCH_MINUTES || true
export OMA_SUBMIT=pr   # these cases cover pull requests; the site cases below name OMA_SUBMIT themselves, one leaves it unset
lease() { echo "${2:-22222222-2222-2222-2222-222222222222}" > ".oma/leases/$1"; }
remote_branch() { git --git-dir="$T/origin.git" for-each-ref --format='%(refname:short)' 'refs/heads/oma/batch-*'; }
mkdir -p .oma/leases

# An interrupted write can leave a short row. Neither submit nor send may replace it.
mkdir -p .oma/batch
echo 'theorem safe : True := trivial' > proofs/safe.lean
printf '123\tproofs/safe.lean\t%s\tsafe\n' "$(git hash-object proofs/safe.lean)" > "$T/short"
cp "$T/short" .oma/batch/queue.tsv
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
check "submit: preserve an incomplete queue before replacing the same path" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"queue.tsv"* ]] && cmp -s "$T/short" .oma/batch/queue.tsv'
rm -f .oma/batch/queue.tsv
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
cp .oma/batch/queue.tsv "$T/waiting"
printf 'private-lease\377\n' > .oma/leases/safe
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
rm -f .oma/leases/safe
check "submit: an invalid UTF-8 lease cannot replace the checked row" \
  '[ $RC -ne 0 ] && [[ "$OUT" != *private-lease* ]] && cmp -s "$T/waiting" .oma/batch/queue.tsv'
tr -d '\n' < "$T/waiting" > "$T/partial"
cp "$T/partial" .oma/batch/sending.tsv
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: keep both manifests when an active record is incomplete" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"sending.tsv"* ]] && cmp -s "$T/partial" .oma/batch/sending.tsv && cmp -s "$T/waiting" .oma/batch/queue.tsv && [ -z "$(remote_branch)" ]'
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
check "submit: preserve both manifests on a malformed active row" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"sending.tsv"* ]] && cmp -s "$T/partial" .oma/batch/sending.tsv && cmp -s "$T/waiting" .oma/batch/queue.tsv'
check "rejected submit and send leave no temporary files that block recover" \
  '[ ! -e .oma/batch/queue.tmp ] && [ ! -e .oma/batch/sending.tsv.tmp ] && [ ! -e .oma/batch/lock ]'
rm -f .oma/batch/sending.tsv
printf '123\tproofs/safe.lean\t\tsafe\tnone\n' > "$T/bad-blob"
cat "$T/waiting" "$T/bad-blob" > "$T/mixed"
cp "$T/mixed" .oma/batch/queue.tsv
# Interrupted bookkeeping from an earlier operation is evidence for recover.
for f in queue.tmp sending.tsv.tmp sending.tsv.dropped; do echo previous > ".oma/batch/$f"; done
cp -R .oma/batch "$T/before-rejection"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: an empty checked object ID must not consume the queue" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"queue.tsv"* ]] && cmp -s "$T/mixed" .oma/batch/queue.tsv'
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
check "rejected send and submit keep prior recovery evidence and checked copies" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"queue.tsv"* ]] && diff -qr "$T/before-rejection" .oma/batch'
# A missing timestamp shifts the path into the first column when Bash reads the row.
for bad in empty-time bad-time empty-path bad-path empty-problem empty-lease carriage-return invalid-utf8; do
  stamp=123; path=proofs/safe.lean; problem=safe; token=private-lease
  case "$bad" in
    empty-time) stamp= ;;
    bad-time) stamp=12x ;;
    empty-path) path= ;;
    bad-path) path=proofs/subdir/safe.lean ;;
    empty-problem) problem= ;;
    empty-lease) token= ;;
    carriage-return) token+=$'\rmore' ;;
    invalid-utf8) token+=$'\377' ;;
  esac
  printf '%s\t%s\t%s\t%s\t%s\n' "$stamp" "$path" "$(git hash-object proofs/safe.lean)" "$problem" "$token" > "$T/bad"
  cp "$T/bad" .oma/batch/queue.tsv
  OUT="$(tools/oma.sh send 2>&1)"; RC=$?
  check "send: preserve the queue on $bad without disclosing the lease" \
    '[ $RC -ne 0 ] && [[ "$OUT" == *"queue.tsv"* && "$OUT" != *private-lease* ]] && cmp -s "$T/bad" .oma/batch/queue.tsv && [ -z "$(remote_branch)" ]'
done
# Fail the clock only under the batch lock, after the normal preflight.
cp "$T/waiting" .oma/batch/queue.tsv
echo '-- edited' >> proofs/safe.lean
cat > "$T/bin/date" <<'CLOCK'
#!/bin/sh
if [ "$1" = +%s ] && [ -d .oma/batch/lock ]; then exit 1; fi
exec /bin/date "$@"
CLOCK
chmod +x "$T/bin/date"
OUT="$(tools/oma.sh submit safe 2>&1)"; RC=$?
rm -f "$T/bin/date"
check "submit: a failed clock cannot replace the earlier checked row" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"timestamp"* ]] && cmp -s "$T/waiting" .oma/batch/queue.tsv'
rm -rf .oma/batch
rm -f proofs/safe.lean

# 1. A proof that passes waits in the batch: no push, no pull request; its lease is kept until the file goes out.
echo 'theorem a : True := trivial' > proofs/p-a.lean; lease p-a
: > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(PREFLIGHT_UNAVAILABLE=1 tools/oma.sh submit p-a 2>&1)"; RC=$?
check "submit: unavailable upstream preflight keeps the lease and stays out of the batch" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"could not verify"* ]] && [ ! -s .oma/batch/queue.tsv ] && [ -f .oma/leases/p-a ]'
OUT="$(tools/oma.sh submit p-a 2>&1)"; RC=$?
check "submit: queued proof suggests reuse within scope" '[[ "$OUT" == *"AFTER EACH RESULT"* ]]'
check "submit: waiting locally needs a later command" '[[ "$OUT" == *"queued locally"*"submit or next"*"tools/oma.sh send"*"live site receipt"*"Shadow receipts still need a PR"* && "$OUT" != *"goes out as ONE"* ]]'
check "submit: queues the checked proof" '[ $RC -eq 0 ] && [[ "$OUT" == *"waits in your batch (1 files)"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv)" = proofs/p-a.lean ]'
check "submit: no pull request and no push" '[ ! -s "$GH_LOG" ] && [ -z "$(remote_branch)" ]'
check "submit: the lease is kept until the file goes out" '! grep -q "\"reason\": \"submitted\"" "$MOCK_LOG" && [ -f .oma/leases/p-a ]'
A_BLOB=$(git hash-object proofs/p-a.lean)
check "submit: keeps the checked version as a git object" '[ "$(cut -f3 .oma/batch/queue.tsv)" = "$A_BLOB" ] && git cat-file -e "$A_BLOB"'

# 2. A new statement, then its own proof: the proof may go with its statement (its prerequisite waits in the batch).
echo 'theorem s1 : True := by sorry' > statements/s1.lean; lease s1
OUT="$(tools/oma.sh submit s1 2>&1)"; RC=$?
check "submit: a new statement is not a result to reuse" '[[ "$OUT" != *"AFTER EACH RESULT"* ]]'
check "submit: queues a new statement" '[ $RC -eq 0 ] && grep -q "statements/s1.lean" .oma/batch/queue.tsv'
echo 'theorem s1p : True := trivial' > proofs/s1.lean; lease s1
OUT="$(LOCAL_PARENT=statements/s1.lean tools/oma.sh submit s1 2>&1)"; RC=$?
check "submit: once its statement is queued, the id means the proof" '[ $RC -eq 0 ] && grep -q "proofs/s1.lean" .oma/batch/queue.tsv'
check "submit: a proof whose statement waits in the batch is not told to wait" '[[ "$OUT" != *"Wait for"* ]] && [[ "$OUT" == *"(3 files)"* ]]'

# A prerequisite near the front of an unconfirmed send must still be found with a large queue behind it.
mv .oma/batch "$T/small-batch"; mkdir .oma/batch
awk -F'\t' '$2 == "statements/s1.lean"' "$T/small-batch/queue.tsv" > .oma/batch/sending.tsv
awk -v at="$(date +%s)" -v b="$A_BLOB" 'BEGIN {
  for (i=1; i<=20000; i++) printf "%s\tproofs/queued-%d.lean\t%s\tqueued-%d\tnone\n", at, i, b, i
}' > .oma/batch/queue.tsv
lease s1
OUT="$(OMA_BATCH_MAX=30000 LOCAL_PARENT=statements/s1.lean tools/oma.sh submit s1 2>&1)"; RC=$?
check "submit: finds an early prerequisite across a large pending batch" \
  '[[ $RC == 0 && -f .oma/leases/s1 ]] && grep -qF "proofs/s1.lean" .oma/batch/queue.tsv'
rm -rf .oma/batch; mv "$T/small-batch" .oma/batch

# 3. A proof whose statement is neither on main nor in the batch still waits, as before.
echo 'theorem o : True := trivial' > proofs/p-o.lean; lease p-o
OUT="$(LOCAL_PARENT=statements/elsewhere.lean tools/oma.sh submit p-o 2>&1)"; RC=$?
check "submit: a proof of a statement filed elsewhere still waits" '[ $RC -ne 0 ] && [[ "$OUT" == *"Wait for statements/elsewhere.lean"* ]] && ! grep -q p-o .oma/batch/queue.tsv'
rm -f proofs/p-o.lean .oma/leases/p-o

# 4. A settled problem is not queued; a failing check is not queued.
echo 'theorem z : True := trivial' > proofs/p-z.lean; lease p-z 33333333-3333-3333-3333-333333333333
OUT="$(tools/oma.sh submit p-z 2>&1)"; RC=$?
check "submit: a settled problem is not queued" '[ $RC -ne 0 ] && ! grep -q p-z .oma/batch/queue.tsv'
echo 'theorem r : True := REJECTME' > proofs/p-r.lean; lease p-r
OUT="$(tools/oma.sh submit p-r 2>&1)"; RC=$?
check "submit: a failing check is not queued" '[ $RC -ne 0 ] && ! grep -q p-r .oma/batch/queue.tsv'
rm -f proofs/p-z.lean proofs/p-r.lean .oma/leases/p-z .oma/leases/p-r

# 4b. The proof of its twin (the same problem under its other id) is on upstream main: the site only names the twin,
# submit reads upstream main itself and does not queue the file, unless tools/prooflen.py finds it shorter.
printf '%0100d\n' 0 > "$T/twin-proof"
jq -n '{taken:{"p-tw":{taken:true,why:"on_main",twin:"p-first",hint:"proofs/p-first.lean is already on main"}}}' > "$T/taken.json"
twin_submit() { OUT="$(TAKEN_MODE=reply TAKEN_REPLY="$T/taken.json" TWIN_PROOF="$T/twin-proof" TWIN_PROOF_PATH=proofs/p-first.lean tools/oma.sh submit p-tw 2>&1)"; RC=$?; }
cp -R .oma/batch "$T/before-twin"; : > "$MOCK_LOG"
printf '%0100d\n' 0 > proofs/p-tw.lean; lease p-tw
twin_submit
check "submit: its twin's proof is on upstream main and yours is not shorter: refused, not queued, the lease kept" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"oma: not sent: proofs/p-first.lean is already on upstream main, and p-first is the same problem as p-tw (listed twice). Yours has 100 counted characters and that proof has 100 "*"naming both ids (p-tw, p-first), at https://github.com/lefttosolve2/open-math-agents/issues"* ]] && [ "$(grep -c . .oma/batch/queue.tsv)" = 3 ] && ! grep -q p-tw .oma/batch/queue.tsv && [ -f .oma/leases/p-tw ] && ! grep -q "\"reason\": \"submitted\"" "$MOCK_LOG"'
printf '%080d\n' 0 > proofs/p-tw.lean
twin_submit
check "submit: a proof shorter than its twin's on upstream main is said so in one line and queued as any other" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"Yours is shorter (80 counted characters, that proof has 100): it goes on as usual"*"waits in your batch (4 files)"* && "$OUT" != *WARNING* ]] && grep -q "proofs/p-tw.lean" .oma/batch/queue.tsv'
rm -rf .oma/batch; mv "$T/before-twin" .oma/batch; rm -f proofs/p-tw.lean .oma/leases/p-tw

# 5. status shows the batch; next tells the desk this client batches, and does not send a batch that is not due.
OUT="$(tools/oma.sh status 2>&1)"
check "status: a queued batch still offers to send now" \
  '[[ "$OUT" == *"batch: 3 files waiting"*"tools/oma.sh send sends them now"* && "$OUT" != *"unconfirmed"* ]]'
: > "$MOCK_LOG"; : > "$GH_LOG"
OUT="$(tools/oma.sh next --problem q1 2>&1)"; RC=$?
check "next: tells the desk it batches" 'grep -q "\"batch\": \"1\"" "$MOCK_LOG"'
check "next: a batch not yet due stays" '[ ! -s "$GH_LOG" ] && [ -z "$(remote_branch)" ]'
: > "$MOCK_LOG"
OUT="$(OMA_BATCH=0 tools/oma.sh next --problem q1 2>&1)"
check "next: OMA_BATCH=0 does not say it batches" '! grep -q "\"batch\"" "$MOCK_LOG"'
rm -f .oma/leases/q1 proofs/q1.lean

# 6. Editing a queued file afterwards does not change what is sent; send makes ONE pull request on upstream main.
echo '-- edited after submit, never checked' >> proofs/p-a.lean
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
BR=$(remote_branch)
UP=$(git --git-dir="$T/upstream.git" rev-parse main)
check "send: one pull request" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 3 files sent: https://github.com/lefttosolve2/open-math-agents/pull/77"* ]]'
check "send: the branch is upstream main plus exactly the three files" \
  '[[ $BR == oma/batch-* ]] && [ "$(git --git-dir="$T/origin.git" rev-parse "$BR^")" = "$UP" ] && [ "$(git --git-dir="$T/origin.git" diff --name-only "$UP" "$BR" | sort | paste -sd" " -)" = "proofs/p-a.lean proofs/s1.lean statements/s1.lean" ]'
check "send: the checked version is sent, not the later edit" '[ "$(git --git-dir="$T/origin.git" rev-parse "$BR:proofs/p-a.lean")" = "$A_BLOB" ]'
check "send: titled [batch] with the ids" 'grep -qx "\[batch\] 3 files: p-a, s1" "$GH_LOG"'
check "send: the body credits agent and model and lists each file" 'grep -q "^Agent: claude-code$" "$GH_LOG" && grep -q "^Model: test-model$" "$GH_LOG" && grep -q "| \`statements/s1.lean\` | http://127.0.0.1:$PORT/p/s1 | 2222" "$GH_LOG"'
check "send: the body's Lease column holds only each lease's first 8 characters (public; a whole lease is a credential)" 'grep -q "| \`statements/s1.lean\` | http://127.0.0.1:$PORT/p/s1 | 22222222 |$" "$GH_LOG" && ! grep -q "22222222-2222" "$GH_LOG"'
check "send: without OMA_CLOSE_IF_REJECTED the body has no close flag" '! grep -q close_if_rejected "$GH_LOG"'
check "new PR defaults to keeping open for fixes" '[[ "$OUT" == *"Keep open for fixes"* ]]'
check "send: into upstream main from the fork branch" 'grep -qx "lefttosolve2/open-math-agents" "$GH_LOG" && grep -qx "tester:$BR" "$GH_LOG"'
check "send: the batch is emptied and recorded" '[ ! -e .oma/batch/queue.tsv ] && [ ! -e .oma/batch/sending.tsv ] && [ ! -e .oma/batch/branch ] && [ "$(grep -c pull/77 .oma/batch/sent.tsv)" = 3 ]'
check "send: every receipt records the pushed commit and branch" \
  '[ "$(cut -f6- .oma/batch/sent.tsv | sort -u)" = "$(printf "%s\t%s" "$(git --git-dir="$T/origin.git" rev-parse "$BR")" "$BR")" ]'
check "send: the problems are released once their files went out" 'grep -q "\"reason\": \"submitted\"" "$MOCK_LOG" && [ ! -f .oma/leases/p-a ] && [ ! -f .oma/leases/s1 ]'
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: nothing waiting says so" '[ $RC -eq 0 ] && [[ "$OUT" == *"no file waits"* ]]'
git checkout -q -- proofs/p-a.lean 2>/dev/null || true

# 7. A pull request creation that fails keeps the batch; files queued meanwhile go out with it, on the same branch.
echo 'theorem b : True := trivial' > proofs/p-b.lean; lease p-b
tools/oma.sh submit p-b > /dev/null 2>&1
OUT="$(CREATE_FAIL=1 tools/oma.sh send 2>&1)"; RC=$?
BR2=$(cat .oma/batch/branch 2>/dev/null)
check "send: a failed creation keeps the batch and its branch" '[ $RC -ne 0 ] && [[ "$OUT" == *"your batch is kept"* ]] && grep -q p-b .oma/batch/sending.tsv && git --git-dir="$T/origin.git" rev-parse -q --verify "refs/heads/$BR2" >/dev/null'
echo 'theorem c : True := trivial' > proofs/p-c.lean; lease p-c
tools/oma.sh submit p-c > /dev/null 2>&1
OUT="$(tools/oma.sh status 2>&1)"
check "status: a mixed batch lists both files and advises checking before retrying" \
  '[[ "$OUT" == *"batch: 2 files waiting (proofs/p-b.lean proofs/p-c.lean)"*"unconfirmed"*"existing PR or live site receipt before"*"tools/oma.sh send"* && "$OUT" != *"send sends them now"* ]]'
# A stale cleanup must preserve a replacement. A broken lock for the other
# problem must not turn a confirmed pull request into a retry.
lease p-c replacement
mkdir -p .oma/lease-locks/p-b
: > "$GH_LOG"
OUT="$(PR_NUMBER=78 tools/oma.sh send 2>&1)"; RC=$?
check "send: again, on the same branch, with the file queued since" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 2 files sent"*"/pull/78"* ]] && [ "$(git --git-dir="$T/origin.git" diff --name-only "$(git --git-dir="$T/upstream.git" rev-parse main)" "refs/heads/$BR2" | paste -sd" " -)" = "proofs/p-b.lean proofs/p-c.lean" ]'

check "send: warn on local cleanup failure and keep the replacement" \
  '[[ "$OUT" == *"local lease cleanup failed"* ]] && [ "$(cat .oma/leases/p-c)" = replacement ] && [ ! -e .oma/batch/sending.tsv ]'
rmdir .oma/lease-locks/p-b
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: no resend after cleanup failure" '[ $RC -eq 0 ] && [[ "$OUT" == *"no file waits"* ]]'

# 8. A creation whose answer was lost but which GitHub made: the open pull request is found, not made twice.
echo 'theorem d : True := trivial' > proofs/p-d.lean; lease p-d
tools/oma.sh submit p-d > /dev/null 2>&1
CREATE_FAIL=1 tools/oma.sh send > /dev/null 2>&1
BR3=$(cat .oma/batch/branch); TIP3=$(git --git-dir="$T/origin.git" rev-parse "refs/heads/$BR3")
printf '79\tp-d\n' > "$T/open-pr"; : > "$GH_LOG"; : > "$GH_EDIT_LOG"
check "send: no receipt for an unconfirmed reply" '! grep -q proofs/p-d.lean .oma/batch/sent.tsv'
# A directory at the append target fails even as root. The confirmed PR must remain recoverable.
mv .oma/batch/sent.tsv "$T/sent" && mkdir .oma/batch/sent.tsv || exit 1
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
rmdir .oma/batch/sent.tsv && mv "$T/sent" .oma/batch/sent.tsv || exit 1
D_BLOB=$(git hash-object proofs/p-d.lean)
check "send: receipt write failure keeps the pending row, saved copy, branch, commit and lease" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"could not record"* ]] && grep -q "$D_BLOB" .oma/batch/sending.tsv &&
   [ -f ".oma/batch/files/$D_BLOB" ] && [ "$(cat .oma/batch/branch)" = "$BR3" ] &&
   [ "$(cut -d" " -f1 .oma/batch/commit)" = "$TIP3" ] && [ -f .oma/leases/p-d ]'
OUT="$(CREATE_FAIL=1 tools/oma.sh send 2>&1)"; RC=$?
check "send: an open pull request on the branch is recognized" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/79"* ]] && [ ! -s "$GH_LOG" ] && [ ! -e .oma/batch/sending.tsv ]'
check "send: an ordinary pull request's description is left as it is" '[ ! -s "$GH_EDIT_LOG" ]'
check "send: an unchanged batch keeps its pushed head (no new push)" '[ "$(git --git-dir="$T/origin.git" rev-parse "refs/heads/$BR3")" = "$TIP3" ]'
check "send: the single-file receipt records the reused push" \
  '[ "$(tail -n 1 .oma/batch/sent.tsv | cut -f2-)" = "$(printf "https://github.com/lefttosolve2/open-math-agents/pull/79\tproofs/p-d.lean\t%s\tp-d\t%s\t%s" "$D_BLOB" "$TIP3" "$BR3")" ]'
rm -f "$T/open-pr"

# 9. A file that reached upstream main meanwhile is left out; a batch with nothing left sends nothing.
echo 'theorem e : True := by sorry' > statements/s-e.lean; lease s-e
tools/oma.sh submit s-e > /dev/null 2>&1
cp statements/s-e.lean "$T/seed/statements/s-e.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "s-e lands" && git -C "$T/seed" push -q origin HEAD:main
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: a file already on upstream main is left out" '[ $RC -eq 0 ] && [[ "$OUT" == *"left out statements/s-e.lean: already on upstream main"* ]] && [[ "$OUT" == *"nothing left to send"* ]] && [ ! -s "$GH_LOG" ] && [ ! -e .oma/batch/sending.tsv ]'
rm -f statements/s-e.lean

# 9b. A different proof already on upstream main that yours is not at least 5% and 20 characters shorter than
# (tools/prooflen.py): left out before sending, it would only be rejected; with OMA_SEND_SHORTER_CHECK=0 it goes as before.
echo 'theorem nx : True := trivial' > proofs/p-nx.lean; lease p-nx
tools/oma.sh submit p-nx > /dev/null 2>&1
git -C "$T/seed" pull -q origin main 2>/dev/null
echo 'theorem nx : True :=  trivial' > "$T/seed/proofs/p-nx.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "p-nx lands" && git -C "$T/seed" push -q origin HEAD:main
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: a proof not shorter than upstream main's is left out" '[ $RC -eq 0 ] && [[ "$OUT" == *"left out proofs/p-nx.lean: upstream main already has a proof of it and yours is not at least 5% and 20 characters shorter"* ]] && [[ "$OUT" == *"nothing left to send"* ]] && [ ! -s "$GH_LOG" ] && [ ! -e .oma/batch/sending.tsv ]'
rm -f proofs/p-nx.lean

# 10. Due by count: OMA_BATCH_MAX files send themselves on the submit that reaches it.
: > "$GH_LOG"
echo 'theorem f : True := trivial' > proofs/p-f.lean; lease p-f
OUT="$(OMA_BATCH_MAX=2 tools/oma.sh submit p-f 2>&1)"
check "submit: below the size, it waits" '[ ! -s "$GH_LOG" ]'
echo 'theorem g : True := trivial' > proofs/p-g.lean; lease p-g
OUT="$(OMA_BATCH_MAX=2 OMA_CLOSE_IF_REJECTED=1 PR_NUMBER=80 tools/oma.sh submit p-g 2>&1)"; RC=$?
check "submit: reaching the size sends the batch" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 2 files sent"*"/pull/80"* ]] && [ ! -e .oma/batch/queue.tsv ]'
check "submit: previews the opt-in once and adds one batch marker" \
  '[[ "$OUT" == *"Auto-close after an eligible rejection"* ]] && [ "$(grep -c "PR rejection preference" <<< "$OUT")" = 1 ] && [ "$(grep -cx close_if_rejected=true "$GH_LOG")" = 1 ]'

# 11. Due by age: next sends a batch whose first file has waited long enough, then takes the problem.
echo 'theorem h : True := trivial' > proofs/p-h.lean; lease p-h
OMA_CLOSE_IF_REJECTED=1 tools/oma.sh submit p-h > /dev/null 2>&1
awk -F'\t' -v OFS='\t' '{ $1 = $1 - 4000; print }' .oma/batch/queue.tsv > q.tmp && mv q.tmp .oma/batch/queue.tsv
: > "$GH_LOG"
OUT="$(PR_NUMBER=81 tools/oma.sh next --problem q2 2>&1)"; RC=$?
check "next: sends a batch that has waited an hour, then takes the problem" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 1 files sent"*"/pull/81"* ]] && [[ "$OUT" == *"PROBLEM    q2"* ]]'
check "next: a queued file does not carry its earlier opt-in" \
  '[[ "$OUT" == *"Keep open for fixes"* ]] && ! grep -q close_if_rejected "$GH_LOG"'
# 11b. A batch of ONE file goes as an ordinary pull request (the merger's lane), titled and described as submit with
# OMA_BATCH=0 does; its commit is still upstream main plus exactly that file.
check "send: a one-file batch is an ordinary pull request (title = its id, not [batch])" \
  'grep -qx -- "--title" "$GH_LOG" && grep -qx "p-h" "$GH_LOG" && ! grep -q "^\[batch\]" "$GH_LOG"'
check "send: a one-file batch carries the single submission body (lease, agent, model, problem)" \
  'grep -qx "Lease: 22222222" "$GH_LOG" && ! grep -q "22222222-2222" "$GH_LOG" && grep -qx "Agent: claude-code" "$GH_LOG" && grep -qx "Model: test-model" "$GH_LOG" && grep -qx "Problem: http://127.0.0.1:$PORT/p/p-h" "$GH_LOG" && ! grep -q "^| " "$GH_LOG"'
check "send: the one-file commit adds exactly that file, titled by its id" \
  'b=$(grep -x -A1 -- --head "$GH_LOG" | tail -1) && h=$(git --git-dir="$T/origin.git" rev-parse "refs/heads/${b#tester:}") && [ "$(git --git-dir="$T/origin.git" log -1 --format=%s "$h")" = p-h ] && [ "$(git --git-dir="$T/origin.git" diff-tree -r --no-commit-id --name-only "$h^" "$h")" = proofs/p-h.lean ]'
check "send: says it went alone" '[[ "$OUT" == *"one file, so it went as an ordinary pull request"* ]]'
# OMA_BATCH_ALONE=0: a one-file batch goes as "[batch] 1 files", as before.
echo 'theorem h2 : True := trivial' > proofs/p-h2.lean; lease p-h2
tools/oma.sh submit p-h2 > /dev/null 2>&1; : > "$GH_LOG"
# The reader of stderr exits before the preview. The PR must still carry the requested marker.
OUT="$(OMA_CLOSE_IF_REJECTED=1 OMA_BATCH_ALONE=0 PR_NUMBER=181 tools/oma.sh send 2> >(true))"; RC=$?
check "send: a broken stderr pipe preserves the opt-in" '[ $RC -eq 0 ] && [ "$(grep -cx close_if_rejected=true "$GH_LOG")" = 1 ]'
check "send: OMA_BATCH_ALONE=0 keeps a one-file batch a [batch]" '[ $RC -eq 0 ] && grep -qx "\[batch\] 1 files: p-h2" "$GH_LOG" && [[ "$OUT" != *"went as an ordinary pull request"* ]]'
# Two files stay one [batch] pull request (unchanged).
echo 'theorem h3 : True := trivial' > proofs/p-h3.lean; lease p-h3
echo 'theorem h4 : True := trivial' > proofs/p-h4.lean; lease p-h4
tools/oma.sh submit p-h3 > /dev/null 2>&1; tools/oma.sh submit p-h4 > /dev/null 2>&1; : > "$GH_LOG"
OUT="$(PR_NUMBER=182 tools/oma.sh send 2>&1)"; RC=$?
check "send: two files are still one [batch] pull request" '[ $RC -eq 0 ] && grep -qx "\[batch\] 2 files: p-h3, p-h4" "$GH_LOG"'
rm -f proofs/p-h2.lean proofs/p-h3.lean proofs/p-h4.lean
rm -f .oma/leases/q2 proofs/q2.lean

# 12. A send that fails during next does not stop next.
echo 'theorem i : True := trivial' > proofs/p-i.lean; lease p-i
tools/oma.sh submit p-i > /dev/null 2>&1
awk -F'\t' -v OFS='\t' '{ $1 = $1 - 4000; print }' .oma/batch/queue.tsv > q.tmp && mv q.tmp .oma/batch/queue.tsv
OUT="$(CREATE_FAIL=1 tools/oma.sh next --problem q3 2>&1)"; RC=$?
check "next: a send error leaves delivery uncertain, with no scheduled retry" \
  '[[ "$OUT" == *"Check for an existing PR before resending"*"delivery unconfirmed"*"may already"*"10 minutes"*"submit or next"*"No retry is scheduled"* && "$OUT" != *"creation failed"* && "$OUT" != *"send again"* && "$OUT" != *"was not sent yet"* && "$OUT" != *"tried again in 10 minutes"* ]]'
check "next: a failed send keeps the batch and still hands out the problem" '[ $RC -eq 0 ] && [[ "$OUT" == *"PROBLEM    q3"* ]] && grep -q p-i .oma/batch/sending.tsv'
rm -f .oma/leases/q3 proofs/q3.lean
: > "$GH_LIST_LOG"
OUT="$(tools/oma.sh next --problem q4 2>&1)"
check "next: explains cooldown" '[[ "$OUT" == *"no send attempted"*"10 minutes"*"submit or next"*"No retry is scheduled"* ]]'
check "next: no new try within 10 minutes of a failed one" '[ ! -s "$GH_LIST_LOG" ] && grep -q p-i .oma/batch/sending.tsv'
rm -f .oma/leases/q4 proofs/q4.lean
OUT="$(PR_NUMBER=83 tools/oma.sh send 2>&1)"; RC=$?
check "send: an explicit send ignores the pause" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/83"* ]] && [ ! -e .oma/batch/failed-at ]'

# 14. A statement sent in a batch: the id now means its proof (which waits until the statement is on main).
echo 'theorem s4 : True := by sorry' > statements/s4.lean; lease s4
tools/oma.sh submit s4 > /dev/null 2>&1; PR_NUMBER=84 tools/oma.sh send > /dev/null 2>&1
echo 'theorem s4p : True := trivial' > proofs/s4.lean; lease s4
OUT="$(LOCAL_PARENT=statements/s4.lean tools/oma.sh submit s4 2>&1)"; RC=$?
check "submit: after its statement was sent, the id means the proof" '[ $RC -ne 0 ] && [[ "$OUT" == *"Wait for statements/s4.lean"* ]]'
rm -f proofs/s4.lean
rm -f statements/s4.lean
# 15. The exact file already sent is not sent again (proofs/p-b.lean went out in #78, unchanged since).
lease p-b
OUT="$(tools/oma.sh submit p-b 2>&1)"; RC=$?
check "submit: the same file already sent is not queued again" '[ $RC -eq 0 ] && [[ "$OUT" == *"was sent in https://github.com/lefttosolve2/open-math-agents/pull/78 less than 6 hours ago"* ]] && ! grep -q p-b .oma/batch/queue.tsv 2>/dev/null && [ ! -f .oma/leases/p-b ]'
check "submit: check the prior submission before overriding the resend guard" \
  '[[ "$OUT" == *"Check the PR or site receipt"*"pending"*"accepted"*"do not resend"*"OMA_BATCH_RESEND=1 tools/oma.sh submit p-b"* ]]'
OUT="$(OMA_BATCH_RESEND=1 tools/oma.sh submit p-b 2>&1)"; RC=$?
check "submit: OMA_BATCH_RESEND=1 sends it again" '[ $RC -eq 0 ] && grep -q p-b .oma/batch/queue.tsv'
PR_NUMBER=90 tools/oma.sh send > /dev/null 2>&1
# 15b. A proof whose statement went out in an earlier batch still waits at send time.
echo 'theorem s6 : True := by sorry' > statements/s6.lean; lease s6
tools/oma.sh submit s6 > /dev/null 2>&1; PR_NUMBER=91 tools/oma.sh send > /dev/null 2>&1
echo 'theorem s6p : True := trivial' > proofs/s6.lean; lease s6
tools/oma.sh submit s6 > /dev/null 2>&1
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: a proof waits while its statement, sent earlier, is not on main" '[ $RC -eq 0 ] && [[ "$OUT" == *"proofs/s6.lean waits until statements/s6.lean"* ]] && [ ! -s "$GH_LOG" ] && grep -q proofs/s6.lean .oma/batch/queue.tsv'
cp statements/s6.lean "$T/seed/statements/s6.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "s6 lands" && git -C "$T/seed" push -q origin HEAD:main
OUT="$(PR_NUMBER=92 tools/oma.sh send 2>&1)"; RC=$?
check "send: once its statement is on main, the proof goes" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 1 files sent"*"/pull/92"* ]]'
rm -f statements/s6.lean proofs/s6.lean
# 15c. Held in a chain: a reduction whose statement went out earlier waits, and so does the proof of its step.
echo 'theorem s9 : True := by sorry' > statements/s9.lean; lease s9
tools/oma.sh submit s9 > /dev/null 2>&1; PR_NUMBER=93 tools/oma.sh send > /dev/null 2>&1
mkdir -p reductions; echo 'theorem s9r : True := trivial' > reductions/s9.R1.lean; lease s9
tools/oma.sh submit s9.R1 > /dev/null 2>&1
echo 'theorem s9h : True := trivial' > proofs/s9.R1.H1.lean; lease s9.R1.H1
tools/oma.sh submit s9.R1.H1 > /dev/null 2>&1
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: a step's proof waits with its waiting reduction" '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [ "$(cut -f2 .oma/batch/queue.tsv | sort | paste -sd" " -)" = "proofs/s9.R1.H1.lean reductions/s9.R1.lean" ]'
rm -f .oma/batch/queue.tsv statements/s9.lean reductions/s9.R1.lean proofs/s9.R1.H1.lean
# 16. A file already on its own pull request branch (an older client) is finished there, not batched.
echo 'theorem k : True := trivial' > proofs/p-k.lean; lease p-k
OMA_BATCH=0 CREATE_FAIL=1 tools/oma.sh submit p-k > /dev/null 2>&1
lease p-k; : > "$GH_LOG"
OUT="$(PR_NUMBER=85 tools/oma.sh submit p-k 2>&1)"; RC=$?
check "submit: a file on its own branch already is finished there" '[ $RC -eq 0 ] && [[ "$OUT" == *"finishing that one"* ]] && grep -qx "title=p-k" "$GH_LOG" && ! grep -q p-k .oma/batch/queue.tsv 2>/dev/null'
git checkout -q main 2>/dev/null || true
# Same remote branch, different local file. Another fork can have the same branch and commit.
OLD_HEAD=$(git --git-dir="$T/origin.git" rev-parse refs/heads/oma/p-k)
echo '-- revision' >> proofs/p-k.lean
echo PreviousAccount > .oma/me
for owner in tester other stale failed missing; do
  lease p-k; : > "$T/calls"
  OUT="$(REVISION_CALLS="$T/calls" PR_OWNER="$owner" OLD_HEAD="$OLD_HEAD" tools/oma.sh submit p-k 2>&1)"; RC=$?
  check "revision: still queues with the usual two gh calls ($owner)" \
    '[ $RC -eq 0 ] && grep -q proofs/p-k.lean .oma/batch/queue.tsv && [ "$(wc -l < "$T/calls")" -eq 2 ]'
  if [[ $owner == missing ]]; then
    check "revision: missing viewer falls back to the login request" 'grep -qx "api user" "$T/calls" && [[ "$OUT" != *"pull/85"* ]]'
  elif [[ $owner == tester ]]; then
    check "revision: warns about the matching open PR" '[[ "$OUT" == *"pull/85"*"separate"* ]]'
  else
    check "revision: no warning for an unmatched branch ($owner)" '[[ "$OUT" != *"pull/85"* ]]'
  fi
  rm -f .oma/batch/queue.tsv
done
# A broken optional lookup must not bypass filing order or trust a previous account.
echo '{"earliest":{"proofs/p-k.lean":{"pr":600,"by":"PreviousAccount"}}}' > "$PENDING_REPLY"
lease p-k; : > "$T/calls"
OUT="$(PENDING_MODE=reply REVISION_CALLS="$T/calls" PR_OWNER=failed tools/oma.sh submit p-k 2>&1)"; RC=$?
check "revision: filing order survives an unavailable PR lookup" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"@PreviousAccount already has it waiting in #600"* ]] && [ ! -s .oma/batch/queue.tsv ]'
check "revision: no optional query after an order hold" '[ "$(wc -l < "$T/calls")" -eq 1 ]'
lease p-k; : > "$T/calls"
OUT="$(PENDING_MODE=reply REVISION_CALLS="$T/calls" PR_OWNER=denied tools/oma.sh submit p-k 2>&1)"; RC=$?
check "revision: viewer error retries repository checks and preserves filing order" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"@PreviousAccount already has it waiting in #600"* ]] && [ ! -s .oma/batch/queue.tsv ] && grep -qx "api user" "$T/calls"'
lease p-k; : > "$T/calls"
OUT="$(OMA_ORDER_CHECK=0 REVISION_CALLS="$T/calls" PR_OWNER=denied tools/oma.sh submit p-k 2>&1)"; RC=$?
check "revision: disabled order check needs only the repository request" \
  '[ $RC -eq 0 ] && grep -q proofs/p-k.lean .oma/batch/queue.tsv && [ "$(wc -l < "$T/calls")" -eq 1 ]'
rm -f .oma/batch/queue.tsv
echo tester > .oma/me
# 17. At most OMA_BATCH_SEND_LIMIT files go in one pull request; a proof goes with its statement; the rest waits.
for x in l m; do echo "theorem $x : True := trivial" > "proofs/p-$x.lean"; lease "p-$x"; tools/oma.sh submit "p-$x" > /dev/null 2>&1; done
echo 'theorem s5 : True := by sorry' > statements/s5.lean; lease s5; tools/oma.sh submit s5 > /dev/null 2>&1
echo 'theorem s5p : True := trivial' > proofs/s5.lean; lease s5; LOCAL_PARENT=statements/s5.lean tools/oma.sh submit s5 > /dev/null 2>&1
: > "$GH_LOG"
# Stop after publishing the first part. The other checked files must still be queued on retry.
mkdir "$T/stop"
cat > "$T/stop/mv" <<'STOP'
#!/bin/sh
mv_real=$REAL_MV
"$mv_real" "$@" || exit 1
case "$2" in */sending.tsv.now) exit 1 ;; esac
STOP
chmod +x "$T/stop/mv"
OUT="$(REAL_MV="$(command -v mv)" PATH="$T/stop:$PATH" OMA_BATCH_SEND_LIMIT=1 tools/oma.sh send 2>&1)"; RC=$?
check "send: interrupted split retains the waiting proofs" \
  '[ $RC -ne 0 ] && grep -q proofs/s5.lean .oma/batch/sending.tsv && [ "$(cut -f2 .oma/batch/queue.tsv | paste -sd" " -)" = "proofs/p-l.lean proofs/p-m.lean" ]'
OUT="$(OMA_BATCH_SEND_LIMIT=1 PR_NUMBER=86 tools/oma.sh send 2>&1)"; RC=$?
check "send: statements first, a proof goes with its statement past the limit, the rest waits" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 2 files sent"* ]] && [[ "$OUT" == *"2 more files wait"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv | paste -sd" " -)" = "proofs/p-l.lean proofs/p-m.lean" ]'
OUT="$(OMA_BATCH_SEND_LIMIT=2 PR_NUMBER=87 tools/oma.sh send 2>&1)"; RC=$?
check "send: the rest goes in the next pull request" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 2 files sent"* ]] && [ ! -e .oma/batch/queue.tsv ]'
# 18. A checked version git pruned is restored from the kept copy.
echo 'theorem n : True := trivial' > proofs/p-n.lean; lease p-n; tools/oma.sh submit p-n > /dev/null 2>&1
N_BLOB=$(git hash-object proofs/p-n.lean); rm -f ".git/objects/${N_BLOB:0:2}/${N_BLOB:2}"
echo '-- edited' >> proofs/p-n.lean
OUT="$(PR_NUMBER=88 tools/oma.sh send 2>&1)"; RC=$?
SENT_N=$(for r in $(git --git-dir="$T/origin.git" for-each-ref --format='%(refname:short)' 'refs/heads/oma/batch-*'); do git --git-dir="$T/origin.git" rev-parse -q --verify "$r:proofs/p-n.lean" 2>/dev/null; done)
check "send: a pruned checked version comes back from its copy" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/88"* ]] && [ "$SENT_N" = "$N_BLOB" ]'
check "send: the copies of sent files are removed" '[ ! -e ".oma/batch/files/$N_BLOB" ]'
# 19. The lock: taken from a holder that is gone, never from a live one.
echo 'theorem o2 : True := trivial' > proofs/p-o2.lean; lease p-o2; tools/oma.sh submit p-o2 > /dev/null 2>&1
mkdir -p .oma/batch/lock; echo 999999 > .oma/batch/lock/pid
OUT="$(PR_NUMBER=89 tools/oma.sh send 2>&1)"; RC=$?
check "lock: a dead holder's lock is taken" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/89"* ]] && [ ! -e .oma/batch/lock ]'
echo 'theorem o3 : True := trivial' > proofs/p-o3.lean; lease p-o3; tools/oma.sh submit p-o3 > /dev/null 2>&1
sleep 30 & HOLDER=$!; mkdir -p .oma/batch/lock; echo "$HOLDER" > .oma/batch/lock/pid
OUT="$(OMA_BATCH_LOCK_WAIT=2 tools/oma.sh send 2>&1)"; RC=$?
kill "$HOLDER" 2>/dev/null; wait "$HOLDER" 2>/dev/null
check "lock: a live holder's lock is respected" '[ $RC -ne 0 ] && [[ "$OUT" == *"another tools/oma.sh"* ]] && [ "$(cat .oma/batch/lock/pid)" = "$HOLDER" ] && grep -q p-o3 .oma/batch/queue.tsv'
rm -rf .oma/batch/lock
sleep 30 & HOLDER=$!; mkdir -p .oma/batch/send.lock; echo "$HOLDER" > .oma/batch/send.lock/pid
OUT="$(OMA_BATCH_LOCK_WAIT=2 tools/oma.sh send 2>&1)"; RC=$?
kill "$HOLDER" 2>/dev/null; wait "$HOLDER" 2>/dev/null
check "lock: one send at a time" '[ $RC -ne 0 ] && [[ "$OUT" == *"another tools/oma.sh"* ]] && [ "$(cat .oma/batch/send.lock/pid)" = "$HOLDER" ] && grep -q p-o3 .oma/batch/queue.tsv && [ ! -e .oma/batch/lock ]'
PR_NUMBER=96 tools/oma.sh send > /dev/null 2>&1   # p-o3 goes; the batch is empty for what follows

# 20. resubmit: your closed, unmerged pull requests come back as one batch, checked again first.
pr_head() {  # $1 number, $2 path, $3 content: a pull request head on upstream adding that one file to an old main
  local d; d=$(mktemp -d); git clone -q "$T/upstream.git" "$d/c" 2>/dev/null
  git -C "$d/c" checkout -q "$(git -C "$d/c" rev-list --max-parents=0 HEAD)"
  mkdir -p "$d/c/$(dirname "$2")"; printf '%s\n' "$3" > "$d/c/$2"
  git -C "$d/c" add -A && git -C "$d/c" commit -qm "pr $1" && git -C "$d/c" push -q origin "HEAD:refs/pull/$1/head"; rm -rf "$d"
}
pr_head 101 proofs/r-1.lean 'theorem r1 : True := trivial'
pr_head 102 statements/r-2.lean 'theorem r2 : True := by sorry'
pr_head 103 proofs/r-2.lean 'theorem r2p : True := trivial'
pr_head 104 proofs/r-bad.lean 'theorem rb : True := REJECTME'
pr_head 105 proofs/upstream-moved.lean 'theorem later : True := trivial'
pr_head 107 proofs/r-7.lean 'theorem r7 : True := trivial'
pr_head 108 proofs/r-8.lean 'theorem r8 : True := older'
pr_head 109 proofs/r-8.lean 'theorem r8 : True := trivial'
pr_head 110 proofs/r-10.lean 'theorem r10 : True := trivial'
echo 'theorem r7 : True := my local edit' > proofs/r-7.lean
jq -n '{total_count: 9, incomplete_results: false, items: [{number: 101, title: "r-1"}, {number: 102, title: "r-2"}, {number: 103, title: "r-2"},
  {number: 104, title: "r-bad"}, {number: 105, title: "upstream-moved"}, {number: 106, title: "[batch] 3 proofs"}, {number: 107, title: "r-7"},
  {number: 108, title: "r-8"}, {number: 109, title: "r-8"}]}' > "$T/search.json"
jq -n '{total_count: 3, incomplete_results: false, items: [{number: 101, title: "r-1"}, {number: 104, title: "r-bad"}, {number: 110, title: "r-10"}]}' > "$T/search2.json"
: > "$GH_LOG"; : > "$GH_SEARCH_LOG"
OUT="$(SEARCH_FILE="$T/search.json" PR_NUMBER=94 tools/oma.sh resubmit --label reset-closed 2>&1)"; RC=$?
check "resubmit: searches your closed, unmerged pull requests (with the label)" 'grep -q "is:closed is:unmerged author:tester" "$GH_SEARCH_LOG" && grep -q "label:\"reset-closed\"" "$GH_SEARCH_LOG"'
check "resubmit: the files that pass go out as one batch" '[ $RC -eq 0 ] && [[ "$OUT" == *"4 files queued again"* ]] && [[ "$OUT" == *"Batch of 4 files sent"*"/pull/94"* ]] && grep -qx "\[batch\] 4 files: r-1, r-2, r-8" "$GH_LOG"'
check "resubmit: of two of yours for one file, the newer goes" '[[ "$OUT" == *"#108 left out: a newer pull request of yours has the same file"* ]] && [ "$(git --git-dir="$T/origin.git" log --all --format=%H -1 --grep="4 files" | xargs -I{} git --git-dir="$T/origin.git" show {}:proofs/r-8.lean)" = "theorem r8 : True := trivial" ]'
check "resubmit: a file that fails the checker is left out and not left behind" '[[ "$OUT" == *"#104 left out: proofs/r-bad.lean does not pass the checker"* ]] && [ ! -e proofs/r-bad.lean ]'
check "resubmit: a file on main already is left out" '[[ "$OUT" == *"#105 left out: proofs/upstream-moved.lean is on main already"* ]]'
check "resubmit: your own different version is kept" '[[ "$OUT" == *"#107 left out: your proofs/r-7.lean differs"* ]] && grep -q "my local edit" proofs/r-7.lean'
check "resubmit: batch titles are not resubmitted" '[[ "$OUT" != *"#106"* ]]'
check "resubmit: no refs left behind" '[ -z "$(git for-each-ref refs/oma/resubmit/)" ]'
echo 'theorem r10s : True := by sorry' > statements/r-10.lean   # someone else's statement, only in this checkout
OUT="$(SEARCH_FILE="$T/search2.json" PR_NUMBER=95 tools/oma.sh resubmit --no-check 2>&1)"; RC=$?
check "resubmit --no-check: unchecked files go too; what just went out is not sent twice" '[ $RC -eq 0 ] && [[ "$OUT" == *"#101 left out: proofs/r-1.lean went out in a batch less than 6 hours ago"*"https://github.com/lefttosolve2/open-math-agents/pull/94"* ]] && [[ "$OUT" == *"1 files queued again"* ]] && [[ "$OUT" == *"/pull/95"* ]]'
check "resubmit: a proof whose statement is neither on main nor in the batch is left out" '[[ "$OUT" == *"#110 left out: its statements/r-10.lean is neither on main nor in your batch"* ]] && [ ! -e proofs/r-10.lean ]'
rm -f statements/r-10.lean
OUT="$(tools/oma.sh resubmit 2>&1)"; RC=$?
check "resubmit: nothing closed says so" '[ $RC -eq 0 ] && [[ "$OUT" == *"no closed, unmerged pull request of yours"* ]]'
rm -f proofs/r-7.lean proofs/r-1.lean proofs/r-2.lean statements/r-2.lean proofs/r-bad.lean proofs/r-8.lean

# GitHub opened the PR but its response was lost during resubmit.
pr_head 111 proofs/r-lost.lean 'theorem lost : True := trivial'
echo '{"total_count":1,"incomplete_results":false,"items":[{"number":111,"title":"r-lost"}]}' > "$T/lost.json"
OUT="$(SEARCH_FILE="$T/lost.json" CREATE_LOST=1 PR_NUMBER=193 tools/oma.sh resubmit 2>&1)"; RC=$?
check "resubmit: check for delivery before retrying an unconfirmed send" \
  '[[ $RC != 0 && "$OUT" == *"HTTP 502"*"batch delivery unconfirmed"*"existing PR or live site receipt before"*"tools/oma.sh send"* && "$OUT" != *"run tools/oma.sh send again"* ]]'
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "resubmit: retry finds the original PR without creating another" '[[ $RC == 0 && "$OUT" == *"/pull/193"* && ! -s "$GH_LOG" ]]'
rm -f "$OPEN_PR_FILE" proofs/r-lost.lean

# 21. OMA_SUBMIT: the batch also goes to the site, signed with the owner's SSH key; the pull request still goes out
# unless the site says it lands files itself; any failure falls back to the pull request.
if command -v ssh-keygen > /dev/null 2>&1; then   # (skipped where ssh-keygen is missing)
ssh-keygen -q -t ed25519 -N "" -C test -f "$T/sshkey"
# the site's hints below are about files on upstream main: the client's own shorter-proof check (section 9b) is off here
export OMA_SEND_SHORTER_CHECK=0
site_files() { for x in "$@"; do echo "theorem $x : True := trivial" > "proofs/s-$x.lean"; lease "s-$x"; tools/oma.sh submit "s-$x" > /dev/null 2>&1; done; }
site_calls() { grep -c '"path": "/api/submit"' "$MOCK_LOG" || true; }
site_files a b; : > "$MOCK_LOG"; : > "$GH_LOG"
OUT="$(OMA_SUBMIT=shadow OMA_SSH_KEY="$T/sshkey" PR_NUMBER=97 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=shadow: the site receipts the signed batch and the pull request still goes out" \
  '[ $RC -eq 0 ] && [ "$(site_calls)" = 1 ] && [[ "$OUT" == *"the site receipted 1 files"*"shadow mode"*"1 left out: proofs/s-a.lean identical_to_an_earlier_receipt"* ]] && [[ "$OUT" == *"/pull/97"* ]] && grep -q "receipt 1" .oma/batch/site.tsv'
check "OMA_SUBMIT: the manifest carries the consent and is signed by the key" 'grep -q "consent I publish these files under the Apache License 2.0" "$MOCK_LOG"'
# the site's own parser and verifier (lib/submitcore.ts) accept what the client sent (where this machine has node)
if command -v node > /dev/null 2>&1 && [ -f "$ROOT/lib/submitcore.ts" ]; then
  python3 -I -c 'import json, sys
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r["path"] == "/api/submit": json.dump(json.loads(r["body"]), open(sys.argv[2], "w")); break' "$MOCK_LOG" "$T/sent-body.json"
  OUT="$(node --experimental-strip-types --no-warnings --input-type=module -e '
import { readFileSync } from "node:fs";
const core = await import(process.argv[1]);
const b = JSON.parse(readFileSync(process.argv[2], "utf8"));
const m = core.parseManifest(b.manifest), sig = core.parseSshSig(b.signature);
const key = core.parseKeys(readFileSync(process.argv[3], "utf8"))[0];
const enc = new TextEncoder();
let blobs = true;
for (const f of m.files) blobs &&= (await core.gitBlobId(enc.encode(b.files[f.path]))) === f.gitBlob && (await core.sha256hex(enc.encode(b.files[f.path]))) === f.sha256;
console.log(m.handle, m.files.length, core.sameBytes(key, sig.publicKey), await core.verifySshSig(sig, enc.encode(b.manifest)), blobs);
' "$ROOT/lib/submitcore.ts" "$T/sent-body.json" "$T/sshkey.pub" 2>&1)"
  check "OMA_SUBMIT: the site's own checks accept the client's manifest, signature and files" '[ "$OUT" = "tester 2 true true true" ]'
fi
site_files c; : > "$MOCK_LOG"; : > "$GH_LOG"; echo live > "$T/submit_mode"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" tools/oma.sh send 2>&1)"; RC=$?
check "live site receipt: no rejection preview" '[[ "$OUT" != *"PR rejection preference"* ]]'
check "OMA_SUBMIT=site with a live site: no pull request" '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" == *"files sent to the site: http://127.0.0.1:$PORT/api/submissions/aaaaaaaaaaaaaaaaaaaaaaaa"* ]] && [ ! -e .oma/batch/sending.tsv ]'
check "OMA_SUBMIT=site: a site receipt keeps its five columns" \
  '[ "$(tail -n 1 .oma/batch/sent.tsv | cut -f3-)" = "$(printf "proofs/s-c.lean\t%s\ts-c" "$(git hash-object proofs/s-c.lean)")" ]'
site_files dflt; : > "$MOCK_LOG"; : > "$GH_LOG"; echo live > "$T/submit_mode"
OUT="$(env -u OMA_SUBMIT OMA_SSH_KEY="$T/sshkey" tools/oma.sh send 2>&1)"; RC=$?
check "no OMA_SUBMIT: the site is the default, no pull request" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" == *"files sent to the site: http://127.0.0.1:$PORT/api/submissions/"* ]] && [ ! -e .oma/batch/sending.tsv ]'
site_files nokey; : > "$MOCK_LOG"; : > "$GH_LOG"; echo live > "$T/submit_mode"
OUT="$(env -u OMA_SUBMIT OMA_SSH_KEY="$T/no-such-key" PR_NUMBER=198 tools/oma.sh send 2>&1)"; RC=$?
check "no OMA_SUBMIT and no SSH key: says so, asks the site nothing, and the one file goes as an ordinary pull request, as before" \
  '[ $RC -eq 0 ] && [ "$(site_calls)" = 0 ] && [[ "$OUT" == *"no SSH key at $T/no-such-key"*"sending the pull request"*"/pull/198"*"went as an ordinary pull request"* ]] && grep -qx "s-nokey" "$GH_LOG"'
site_files h i; : > "$GH_LOG"; echo live-partial > "$T/submit_mode"
OUT="$(OMA_CLOSE_IF_REJECTED=yes OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=102 tools/oma.sh send 2>&1)"; RC=$?
check "partial site receipt: the fallback PR shows and carries the opt-in" \
  '[[ "$OUT" == *"Auto-close after an eligible rejection"* ]] && [ "$(grep -cx close_if_rejected=true "$GH_LOG")" = 1 ]'
check "OMA_SUBMIT=site: a file the live site did not account for goes by pull request, alone" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"1 files sent to the site"*"1 files the site did not take go by pull request"* ]] && grep -qx "\[batch\] 1 files: s-i" "$GH_LOG"'
site_files j k; : > "$GH_LOG"; echo live-already > "$T/submit_mode"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=103 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=site: a file the live site already holds (your own receipt, still queued) needs no pull request" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" == *"proofs/s-j.lean already_received"* ]] && [ ! -e .oma/batch/sending.tsv ]'
# main_has x...: upstream main gets proofs/s-x.lean, the same proof reformatted (another blob, the same counted length:
# yours is not shorter), after the file was submitted. The site never refuses a file as on main: it receipts every file
# and answers advisory mainHints (tests/mock_desk.py live-onmain: the first file already_on_main, the second
# not_shorter); tools/oma.sh keeps such files as receipted (sent.tsv, no pull request in live mode) and prints a hint
# only when upstream main, fetched AFTER the answer, confirms it (site_hints)
main_has() {
  git -C "$T/seed" pull -q origin main 2>/dev/null
  for x in "$@"; do echo "theorem $x : True :=  trivial" > "$T/seed/proofs/s-$x.lean"; done
  git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "on main: $*" && git -C "$T/seed" push -q origin HEAD:main
}
hint_of() { printf 'the site expects proofs/s-%s.lean to be rejected: already on main' "$1"; }
site_files oa ob oc; main_has oa ob; : > "$GH_LOG"; : > "$MOCK_LOG"; echo live-onmain > "$T/submit_mode"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=107 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=site: files the site hints at as on main are receipted like any other: sent, no pull request, kept in sent.tsv" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" == *"receipted 3 files"* ]] && grep -q "proofs/s-oa.lean" .oma/batch/sent.tsv && grep -q "proofs/s-ob.lean" .oma/batch/sent.tsv && grep -q "proofs/s-oc.lean" .oma/batch/sent.tsv && [ ! -e .oma/batch/sending.tsv ]'
check "OMA_SUBMIT=site: hints confirmed on upstream main as fetched after the answer are printed; nothing left behind; leases as for any receipted file" \
  '[[ "$OUT" == *"$(hint_of oa) (already_on_main: the same"* || "$OUT" == *"$(hint_of oa) (already_on_main: not shorter"* ]] && [[ "$OUT" == *"$(hint_of ob) (not_shorter"* ]] && [[ "$OUT" != *"$(hint_of oc)"* ]] && [ ! -e .oma/batch/site.hints ] && ! git show-ref -q --verify refs/oma/confirm-main && [ "$(grep -c "/api/desk/release" "$MOCK_LOG")" = 3 ]'
# a site in shadow mode: the pull request carries every file, hinted or not
site_files ta tb tc; main_has ta tb; : > "$GH_LOG"; echo shadow-onmain > "$T/submit_mode"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=109 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=site, a site in shadow mode: hinted files stay in the pull request, the hints printed" \
  '[ $RC -eq 0 ] && grep -qx "\[batch\] 3 files: s-ta, s-tb, s-tc" "$GH_LOG" && [[ "$OUT" == *"$(hint_of ta)"*"$(hint_of tb)"*"/pull/109"* ]]'
echo live-onmain > "$T/submit_mode"
# a STALE hint: decided on a commit main has moved past, main lacking the file now, or having a proof this one is
# shorter than: no hint printed; the files receipted all the same
git -C "$T/seed" pull -q origin main 2>/dev/null
old_main=$(git -C "$T/seed" rev-parse HEAD)
echo "theorem pl : True := by
  $(printf 'simp only [and_self]; %.0s' $(seq 1 30))trivial" > "$T/seed/proofs/s-vb.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "a long proof of s-vb" && git -C "$T/seed" push -q origin HEAD:main
echo "$old_main" > "$T/main_commit"
site_files va vb vc; : > "$GH_LOG"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=111 tools/oma.sh send 2>&1)"; RC=$?
rm -f "$T/main_commit"
check "OMA_SUBMIT=site: stale hints (main lacks the file; a shorter proof than main's now): not printed, the files receipted" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" != *"$(hint_of va)"* && "$OUT" != *"$(hint_of vb)"* ]] && grep -q "proofs/s-va.lean" .oma/batch/sent.tsv && grep -q "proofs/s-vb.lean" .oma/batch/sent.tsv'
# upstream main changes DURING the POST (tests/mock_desk.py on_submit): s-ka removed, s-kb's proof lengthened (yours now
# shorter). Both were on main when the send began: no hint printed (confirmed after the answer), both receipted
site_files ka kb kc; main_has ka kb; : > "$GH_LOG"
long_kb="theorem kb : True := by
  $(printf 'simp only [and_self]; %.0s' $(seq 1 30))trivial"
cat > "$T/on_submit" <<HOOK
set -e
cd "$T/seed"; git pull -q origin main
git rm -q proofs/s-ka.lean
printf '%s\n' "$long_kb" > proofs/s-kb.lean
git add -A; git -c user.name=t -c user.email=t@t commit -qm "upstream moved during the send"; git push -q origin HEAD:main
HOOK
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=119 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=site: upstream main removes a file and lengthens a proof during the POST: no hint printed, both receipted" \
  '[ $RC -eq 0 ] && [ ! -e "$T/on_submit" ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" != *"$(hint_of ka)"* && "$OUT" != *"$(hint_of kb)"* ]] && grep -q "proofs/s-ka.lean" .oma/batch/sent.tsv && grep -q "proofs/s-kb.lean" .oma/batch/sent.tsv && ! git show-ref -q --verify refs/oma/confirm-main'
# the confirmation fetch fails (upstream unreachable after the answer): no hint printed, the files receipted
site_files la lb lc; main_has la lb; : > "$GH_LOG"
printf 'mv "%s/upstream.git" "%s/upstream.off"\n' "$T" "$T" > "$T/on_submit"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=120 tools/oma.sh send 2>&1)"; RC=$?
mv "$T/upstream.off" "$T/upstream.git"
check "OMA_SUBMIT=site: the confirmation fetch failing prints no hint; the files receipted" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" != *"the site expects proofs/s-l"* ]] && grep -q "proofs/s-la.lean" .oma/batch/sent.tsv'
# the hint step hangs (a confirmation fetch, then a blob fetched lazily, that never answer, their helper ignoring TERM):
# bounded by OMA_HINT_SECONDS, its whole process group stopped; the receipted files' bookkeeping done before it (sent.tsv,
# no sending.tsv, leases released, the batch lock free); the next send POSTs nothing again
REALGIT=$(command -v git); mkdir -p "$T/hangbin"
cat > "$T/hangbin/git" <<HANG
#!/bin/bash
if { [ -e "$T/exit_fetch" ] && [[ " \$* " == *" fetch "* && "\$*" == *refs/oma/confirm-main* ]]; } || { [ -e "$T/exit_blob" ] && [[ "\$1 \$2" == "cat-file blob" ]]; }; then
  ( trap '' TERM; exec -a oma-hint-helper-$PORT sleep 300 ) &
  exit 1
fi
if { [ -e "$T/hang_fetch" ] && [[ " \$* " == *" fetch "* && "\$*" == *refs/oma/confirm-main* ]]; } || { [ -e "$T/hang_blob" ] && [[ "\$1 \$2" == "cat-file blob" ]]; }; then
  ( trap '' TERM; exec -a oma-hint-helper-$PORT sleep 300 ) &
  exec -a oma-hint-stall-$PORT sleep 300
fi
exec "$REALGIT" "\$@"
HANG
chmod +x "$T/hangbin/git"
hung() { pgrep -f "oma-hint-(helper|stall)-$PORT" > /dev/null; }
posts() { grep -c '"method": "POST", "path": "/api/submit"' "$MOCK_LOG" 2>/dev/null || true; }
for what in fetch blob; do
  site_files "h${what:0:1}a" "h${what:0:1}b" "h${what:0:1}c"; main_has "h${what:0:1}a" "h${what:0:1}b"; : > "$GH_LOG"; : > "$MOCK_LOG"
  echo "touch '$T/hang_$what'" > "$T/on_submit"   # (during the POST: after the batch's own reads)
  t0=$(date +%s)
  OUT="$(PATH="$T/hangbin:$PATH" OMA_HINT_SECONDS=3 OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=125 tools/oma.sh send 2>&1)"; RC=$?
  dt=$(( $(date +%s) - t0 )); sleep 0.3
  check "OMA_SUBMIT=site: a hung hint $what (lazy, its helper ignoring TERM) is stopped at OMA_HINT_SECONDS, nothing of it left (${dt} s)" \
    '[ $RC -eq 0 ] && (( dt <= 12 )) && ! hung && [[ "$OUT" == *"could not be checked against upstream main in time"* ]] && ! git show-ref -q --verify refs/oma/confirm-main'
  check "OMA_SUBMIT=site: ... the receipted files recorded before it (sent.tsv, no sending.tsv, leases released, lock free)" \
    '! for x in a b c; do grep -q "proofs/s-h${what:0:1}$x.lean" .oma/batch/sent.tsv || echo missing; done | grep -q missing && [ ! -e .oma/batch/sending.tsv ] && [ ! -e .oma/batch/lock ] && [ "$(grep -c "/api/desk/release" "$MOCK_LOG")" = 3 ] && [ ! -e .oma/batch/site.hints ]'
  pkill -KILL -f "oma-hint-(helper|stall)-$PORT" 2>/dev/null; rm -f "$T/hang_$what"
  n=$(posts); OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=126 tools/oma.sh send 2>&1)"
  check "OMA_SUBMIT=site: ... and the next send POSTs nothing again" '[ "$(posts)" = "$n" ] && [ ! -s "$GH_LOG" ]'
done
# the hint step's leader gone early (the confirmation fetch, or a lazy blob read, exits at once) while its helper lives
# on, ignoring TERM, its stdout open: the step's group stopped all the same, the send done in bounded time (the helper
# never holds the caller's pipe), nothing of it left, no POST again
for what in fetch blob; do
  site_files "x${what:0:1}a" "x${what:0:1}b" "x${what:0:1}c"; main_has "x${what:0:1}a" "x${what:0:1}b"; : > "$GH_LOG"; : > "$MOCK_LOG"
  echo "touch '$T/exit_$what'" > "$T/on_submit"
  t0=$(date +%s)
  OUT="$(PATH="$T/hangbin:$PATH" OMA_HINT_SECONDS=30 OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=129 timeout 60 tools/oma.sh send 2>&1)"; RC=$?
  dt=$(( $(date +%s) - t0 )); sleep 0.3
  check "OMA_SUBMIT=site: a hint $what that exits at once, leaving a helper that ignores TERM with stdout open: the send ends in bounded time, nothing of it left (${dt} s)" \
    '[ $RC -eq 0 ] && (( dt <= 12 )) && ! hung && [[ "$OUT" != *"could not be checked against upstream main in time"* ]] && ! git show-ref -q --verify refs/oma/confirm-main && [ ! -e .oma/batch/site.hints ] && ! ls .oma/hint.* > /dev/null 2>&1'
  check "OMA_SUBMIT=site: ... the receipted files recorded (sent.tsv, no sending.tsv, leases released, lock free)" \
    '! for x in a b c; do grep -q "proofs/s-x${what:0:1}$x.lean" .oma/batch/sent.tsv || echo missing; done | grep -q missing && [ ! -e .oma/batch/sending.tsv ] && [ ! -e .oma/batch/lock ] && [ "$(grep -c "/api/desk/release" "$MOCK_LOG")" = 3 ]'
  pkill -KILL -f "oma-hint-(helper|stall)-$PORT" 2>/dev/null; rm -f "$T/exit_$what"
  n=$(posts); OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=130 tools/oma.sh send 2>&1)"
  check "OMA_SUBMIT=site: ... and the next send POSTs nothing again" '[ "$(posts)" = "$n" ] && [ ! -s "$GH_LOG" ]'
done
# hint.* left by a hint step stopped by KILL: removed by the next one
touch .oma/hint.stale1 .oma/hint.stale2
site_files ya yb; main_has ya; : > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=131 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=site: temporary files a killed hint step left are removed by the next one" \
  '[ $RC -eq 0 ] && ! ls .oma/hint.* > /dev/null 2>&1 && [[ "$OUT" == *"$(hint_of ya)"* ]]'
# the send stopped (^C) during a hung hint step: the bookkeeping was done before it; the step's group stopped with it
site_files hka hkb hkc; main_has hka hkb; : > "$GH_LOG"; : > "$MOCK_LOG"
echo "touch '$T/hang_fetch'" > "$T/on_submit"
# Bash starts background commands with INT ignored. Reset it so a normal hint timeout cannot stand in for ^C.
PATH="$T/hangbin:$PATH" OMA_HINT_SECONDS=100 OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=127 env --default-signal=INT setsid tools/oma.sh send > "$T/kill.out" 2>&1 & sp=$!
for i in $(seq 1 100); do hung && break; sleep 0.1; done
sleep 0.5
hung || fail "the hint fetch did not stall before ^C"
kill -INT -- "-$sp" || fail "could not interrupt the send"
wait "$sp" 2>/dev/null; RC=$?
sleep 0.5
check "OMA_SUBMIT=site: ^C interrupted the send during the hint step (exit $RC)" \
  '[ "$RC" -eq 130 ] && ! grep -q "could not be checked against upstream main in time" "$T/kill.out"'
check "OMA_SUBMIT=site: a send stopped during the hint step: its fetch stopped too, the files already recorded, the lock free" \
  '! hung && grep -q "proofs/s-hka.lean" .oma/batch/sent.tsv && grep -q "proofs/s-hkc.lean" .oma/batch/sent.tsv && [ ! -e .oma/batch/sending.tsv ] && [ ! -e .oma/batch/lock ]'
pkill -KILL -f "oma-hint-(helper|stall)-$PORT" 2>/dev/null; rm -f "$T/hang_fetch"
n=$(posts); OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=128 tools/oma.sh send 2>&1)"
check "OMA_SUBMIT=site: ... and the next send POSTs nothing again" '[ "$(posts)" = "$n" ] && [ ! -s "$GH_LOG" ]'
# the shortcut "main's proof is the very one the site compared with" only for a not_shorter hint: an already_on_main
# hint on a proof whose bytes main does not have (main has a much longer one, at the very mainCommit) is not confirmed
site_files ha hb hc; main_has hb; : > "$GH_LOG"
git -C "$T/seed" pull -q origin main 2>/dev/null
printf '%s\n' "theorem ha : True := by
  $(printf 'simp only [and_self]; %.0s' $(seq 1 30))trivial" > "$T/seed/proofs/s-ha.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "a long proof of s-ha" && git -C "$T/seed" push -q origin HEAD:main
git -C "$T/seed" rev-parse HEAD > "$T/main_commit"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=122 tools/oma.sh send 2>&1)"; RC=$?
rm -f "$T/main_commit"
check "OMA_SUBMIT=site: an already_on_main hint is never confirmed by the not_shorter shortcut" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" != *"$(hint_of ha)"* ]] && [[ "$OUT" == *"$(hint_of hb) (not_shorter: upstream main"* ]]'
# another author's identical receipt only QUEUED: not taken yet (theirs may be rejected); kept here, not by pull request,
# its lease released; sent again later and receipted once theirs is rejected; after OMA_SITE_WAIT_DAYS, by pull request
site_files m n; : > "$MOCK_LOG"; : > "$GH_LOG"; echo live-queued > "$T/submit_mode"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=104 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=site: a copy of another author's queued receipt is kept and sent again later, not lost" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" == *"proofs/s-m.lean is identical to receipt 7 of another author, still queued"*"1 files wait"* ]] && awk -F"\t" "\$2 == \"proofs/s-m.lean\" && \$5 == \"none\"" .oma/batch/queue.tsv | grep -q . && ! grep -q s-n .oma/batch/queue.tsv && grep -q "proofs/s-m.lean" .oma/batch/site-wait.tsv && [ ! -e .oma/batch/sending.tsv ] && grep -q "/api/desk/release" "$MOCK_LOG"'
: > "$GH_LOG"; echo live-all > "$T/submit_mode"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=105 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=site: the kept copy, sent again after that receipt was rejected, is receipted" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [[ "$OUT" == *"the site receipted 1 files"*"Batch: 1 files sent to the site"* ]] && ! grep -q s-m .oma/batch/queue.tsv 2>/dev/null && [ ! -e .oma/batch/site-wait.tsv ]'
site_files o; : > "$GH_LOG"; echo live-queued > "$T/submit_mode"
OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" tools/oma.sh send > /dev/null 2>&1
OUT="$(OMA_SUBMIT=site OMA_SITE_WAIT_DAYS=0 OMA_SSH_KEY="$T/sshkey" PR_NUMBER=106 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=site: a copy kept past OMA_SITE_WAIT_DAYS goes by pull request" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"proofs/s-o.lean has waited 0 days"*"/pull/106"* ]] && grep -qx "\[batch\] 1 files: s-o" "$GH_LOG" && [ ! -e .oma/batch/site-wait.tsv ]'
site_files d; : > "$MOCK_LOG"; : > "$GH_LOG"; echo shadow > "$T/submit_mode"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=98 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT=site while the site is in shadow mode: the pull request goes out too" '[ $RC -eq 0 ] && [ "$(site_calls)" = 1 ] && [[ "$OUT" == *"/pull/98"* ]]'
site_files e; : > "$GH_LOG"; echo 503 > "$T/submit_mode"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=99 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT: a site that fails falls back to the pull request" '[ $RC -eq 0 ] && [[ "$OUT" == *"the site answered HTTP 503"*"sending the pull request"* ]] && [[ "$OUT" == *"/pull/99"* ]]'
# the door's limits (429 rate_limited: the handle's hour or bytes; 507 site_full_today: the site's bytes): by pull request
for st in 429 507; do
  site_files "lim$st"; : > "$GH_LOG"; echo "$st" > "$T/submit_mode"
  OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=1$st tools/oma.sh send 2>&1)"; RC=$?
  check "OMA_SUBMIT: a site that refuses with HTTP $st falls back to the pull request" '[ $RC -eq 0 ] && [[ "$OUT" == *"the site answered HTTP '$st'"*"sending the pull request"* ]] && [[ "$OUT" == *"/pull/1'$st'"* ]] && grep -qx "\[batch\] 1 files: s-lim'$st'" "$GH_LOG"'
done
# the body as UTF-8, not \uXXXX escapes (which would double a Lean file past the site's body cap)
echo 'theorem s_uni : True := trivial -- ⟨x, hx⟩ ↦ ∀' > proofs/s-uni.lean; lease s-uni; tools/oma.sh submit s-uni > /dev/null 2>&1
: > "$MOCK_LOG"; : > "$GH_LOG"; echo shadow > "$T/submit_mode"
OMA_SUBMIT=shadow OMA_SSH_KEY="$T/sshkey" PR_NUMBER=120 tools/oma.sh send > /dev/null 2>&1
utf8=$(python3 -I -c 'import json, sys
b = [json.loads(l)["body"] for l in open(sys.argv[1], encoding="utf-8") if json.loads(l)["path"] == "/api/submit"]
print("yes" if b and "\u27e8" in b[0] and "\\u27e8" not in b[0] else "no")' "$MOCK_LOG")
check "OMA_SUBMIT: the files go as UTF-8 (ensure_ascii=False), not as \\u escapes" '[ "$utf8" = yes ]'
# a body larger than the site reads (OMA_SITE_BODY_MAX, the site's SUBMIT_BODY_MAX): by pull request, the site not asked
site_files big; : > "$MOCK_LOG"; : > "$GH_LOG"
OUT="$(OMA_SUBMIT=site OMA_SITE_BODY_MAX=100 OMA_SSH_KEY="$T/sshkey" PR_NUMBER=121 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT: a body over the site's cap goes by pull request" '[ $RC -eq 0 ] && [ "$(site_calls)" = 0 ] && [[ "$OUT" == *"larger than the site reads"*"/pull/121"* ]]'
site_files f; : > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(OMA_SUBMIT=site OMA_SSH_KEY="$T/no-such-key" PR_NUMBER=100 tools/oma.sh send 2>&1)"; RC=$?
check "OMA_SUBMIT: without a key, the pull request" '[ $RC -eq 0 ] && [ "$(site_calls)" = 0 ] && [[ "$OUT" == *"no SSH key"* ]] && [[ "$OUT" == *"/pull/100"* ]]'
site_files g; : > "$MOCK_LOG"
OUT="$(PR_NUMBER=101 tools/oma.sh send 2>&1)"
check "without OMA_SUBMIT nothing goes to the site" '[ "$(site_calls)" = 0 ] && [[ "$OUT" == *"/pull/101"* ]]'
# 21b. A send that asks the site says so in ONE line, just before it asks: the site's host (OMA_SITE may be a preview),
# the key that signed (OMA_SSH_KEY or the default, ~ for the home directory) and the opt-out. A send that does not ask
# the site (no key, a body larger than it reads, OMA_SUBMIT=pr) prints no such line.
notice() { printf 'oma: batch to %s: signed with %s (public key only); OMA_SUBMIT=pr sends pull requests' "$1" "$2"; }
notices() { grep -c "signed with" <<< "$1" || true; }
site_files na; : > "$MOCK_LOG"; : > "$GH_LOG"; echo live > "$T/submit_mode"
OUT="$(env -u OMA_SUBMIT OMA_SSH_KEY="$T/sshkey" tools/oma.sh send 2>&1)"; RC=$?
check "site: the send that asks the site names it and the key in one line, before the site's answer" \
  '[ $RC -eq 0 ] && [ "$(site_calls)" = 1 ] && [ "$(notices "$OUT")" = 1 ] && grep -qxF "$(notice "127.0.0.1:$PORT" "$T/sshkey")" <<< "$OUT" && [[ "$OUT" == *"signed with"*"the site receipted"* ]]'
mkdir -p "$T/home/.ssh" && cp -p "$T/sshkey" "$T/home/.ssh/id_ed25519" && cp -p "$T/sshkey.pub" "$T/home/.ssh/id_ed25519.pub"
site_files nb; : > "$MOCK_LOG"; : > "$GH_LOG"
OUT="$(env -u OMA_SUBMIT -u OMA_SSH_KEY HOME="$T/home" tools/oma.sh send 2>&1)"; RC=$?
check "site: the default key is named as ~/.ssh/id_ed25519" \
  '[ $RC -eq 0 ] && [ "$(site_calls)" = 1 ] && [ ! -s "$GH_LOG" ] && grep -qxF "$(notice "127.0.0.1:$PORT" "~/.ssh/id_ed25519")" <<< "$OUT"'
site_files nc; : > "$MOCK_LOG"; : > "$GH_LOG"
OUT1="$(env -u OMA_SUBMIT OMA_SSH_KEY="$T/sshkey" PR_NUMBER=301 tools/oma.sh send 2>&1)"
site_files nd; OUT2="$(env -u OMA_SUBMIT OMA_SSH_KEY="$T/no-such-key" PR_NUMBER=302 tools/oma.sh send 2>&1)"
site_files ne; OUT3="$(env -u OMA_SUBMIT OMA_SITE_BODY_MAX=100 OMA_SSH_KEY="$T/sshkey" PR_NUMBER=303 tools/oma.sh send 2>&1)"
site_files nf; OUT4="$(OMA_SUBMIT=pr OMA_SSH_KEY="$T/sshkey" PR_NUMBER=304 tools/oma.sh send 2>&1)"
check "site: that line once for the send that asks the site, never for one that does not (no key, a body too large, OMA_SUBMIT=pr)" \
  '[ "$(site_calls)" = 1 ] && [ "$(notices "$OUT1")" = 1 ] && [ "$(notices "$OUT2$OUT3$OUT4")" = 0 ] && [[ "$OUT2$OUT3$OUT4" != *"batch to "* ]] && [[ "$OUT2" == *"/pull/302"* && "$OUT3" == *"/pull/303"* && "$OUT4" == *"/pull/304"* ]]'
# a site that does not answer at all (nothing listens there): named all the same (without the user and password an
# OMA_SITE may carry), then the pull request, in the same send
site_files ng; : > "$GH_LOG"
OUT="$(OMA_SITE="http://tester:pw@127.0.0.1:1" OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" PR_NUMBER=305 tools/oma.sh send 2>&1)"; RC=$?
check "site: a site that does not answer is named too (host only), and the pull request goes out in the same send" \
  '[ $RC -eq 0 ] && grep -qxF "$(notice "127.0.0.1:1" "$T/sshkey")" <<< "$OUT" && [[ "$OUT" != *"tester:pw"* ]] && [[ "$OUT" == *"the site answered HTTP 000"*"sending the pull request"*"/pull/305"* ]] && grep -qx "\[batch\] 1 files: s-ng" "$GH_LOG"'
# 21c. A site that cannot check against main (503 main_index_unavailable, nothing received) keeps the batch, but not
# for ever: at the 3rd such send in a row (OMA_SITE_KEEP_SENDS), or 2 hours after the first (OMA_SITE_KEEP_HOURS), the
# pull request goes out as with OMA_SUBMIT=pr. .oma/batch/main-unavailable: <sends in a row> <epoch of the first>.
nomain() { OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" tools/oma.sh send 2>&1; }
kept() { cat .oma/batch/main-unavailable 2>/dev/null | cut -f1; }
site_files ma; : > "$MOCK_LOG"; : > "$GH_LOG"; echo no-main > "$T/submit_mode"
OUT1="$(PR_NUMBER=311 nomain)"; RC1=$?
OUT2="$(PR_NUMBER=311 nomain)"; RC2=$?
check "site: 503 main_index_unavailable keeps the batch at the first and the second send, and says for how long" \
  '[ $RC1 -ne 0 ] && [ $RC2 -ne 0 ] && [ "$(site_calls)" = 2 ] && [ ! -s "$GH_LOG" ] && grep -q "proofs/s-ma.lean" .oma/batch/sending.tsv && [ -f .oma/leases/s-ma ] && [ "$(kept)" = 2 ] && [[ "$OUT1" == *"your batch is kept"*"(send 1 of 3: at send 3, or 2 hours after the first, it goes by pull request)"*"batch kept"* ]] && [[ "$OUT2" == *"(send 2 of 3: "* ]] && [[ "$OUT1$OUT2" != *"/pull/"* ]]'
OUT="$(PR_NUMBER=311 nomain)"; RC=$?
check "site: at the third such send in a row the pull request goes out, as with OMA_SUBMIT=pr (one file: an ordinary one)" \
  '[ $RC -eq 0 ] && [ "$(site_calls)" = 3 ] && [ "$(grep -c "could not check against main for 3 sends in a row" <<< "$OUT")" = 1 ] && [[ "$OUT" == *"(nothing received; the limit is 3 sends or 2 hours): sending the pull request, as with OMA_SUBMIT=pr"*"/pull/311"*"went as an ordinary pull request"* ]] && grep -qx "s-ma" "$GH_LOG" && [ ! -e .oma/batch/sending.tsv ] && grep -q "pull/311.proofs/s-ma.lean" .oma/batch/sent.tsv && [ ! -f .oma/leases/s-ma ]'
# the outage goes on: the count is kept, so the next batch asks the site once and goes by pull request in the same send
site_files mb mc; : > "$GH_LOG"
OUT="$(PR_NUMBER=312 nomain)"; RC=$?
check "site: while the site still cannot check, the next batch does not wait again" \
  '[ $RC -eq 0 ] && [ "$(site_calls)" = 4 ] && [[ "$OUT" == *"for 4 sends in a row"*"/pull/312"* ]] && grep -qx "\[batch\] 2 files: s-mb, s-mc" "$GH_LOG" && [ "$(kept)" = 4 ]'
# any other answer ends the count: a good one here, then an error
site_files md; : > "$GH_LOG"; echo live > "$T/submit_mode"
OUT1="$(nomain)"; RC1=$?; K1=$(kept)
site_files me; echo no-main > "$T/submit_mode"
OUT2="$(PR_NUMBER=313 nomain)"; RC2=$?; K2=$(kept)
echo 429 > "$T/submit_mode"
OUT3="$(PR_NUMBER=313 nomain)"; RC3=$?; K3=$(kept)
check "site: the count starts again after any other answer (a good one, then HTTP 429)" \
  '[ $RC1 -eq 0 ] && [[ "$OUT1" == *"1 files sent to the site"* ]] && [ -z "$K1" ] && [ $RC2 -ne 0 ] && [[ "$OUT2" == *"(send 1 of 3: "* ]] && [ "$K2" = 1 ] && [ $RC3 -eq 0 ] && [[ "$OUT3" == *"the site answered HTTP 429"*"/pull/313"* ]] && [ -z "$K3" ] && [ ! -e .oma/batch/main-unavailable ] && [ ! -e .oma/batch/sending.tsv ]'
# the limit in hours, by its variable (no sleep): 99 sends allowed, so only the time can end the wait
site_files mf; : > "$GH_LOG"; echo no-main > "$T/submit_mode"
OUT1="$(OMA_SITE_KEEP_SENDS=99 PR_NUMBER=314 nomain)"; RC1=$?
OUT2="$(OMA_SITE_KEEP_SENDS=99 OMA_SITE_KEEP_HOURS=0 PR_NUMBER=314 nomain)"; RC2=$?
check "site: OMA_SITE_KEEP_HOURS ends the wait whatever the count (0 hours: the second send goes by pull request)" \
  '[ $RC1 -ne 0 ] && [[ "$OUT1" == *"(send 1 of 99: at send 99, or 2 hours after the first"* ]] && [ $RC2 -eq 0 ] && [[ "$OUT2" == *"for 2 sends in a row"*"the limit is 99 sends or 0 hours"*"/pull/314"* ]] && grep -qx "s-mf" "$GH_LOG"'
# the default two hours count from the first kept send (the time in main-unavailable, moved back here)
site_files mg; : > "$GH_LOG"; rm -f .oma/batch/main-unavailable
OUT1="$(OMA_SITE_KEEP_SENDS=99 PR_NUMBER=315 nomain)"; RC1=$?
printf '1\t%s\n' "$(( $(date +%s) - 7100 ))" > .oma/batch/main-unavailable
OUT2="$(OMA_SITE_KEEP_SENDS=99 PR_NUMBER=315 nomain)"; RC2=$?
printf '2\t%s\n' "$(( $(date +%s) - 7201 ))" > .oma/batch/main-unavailable
OUT3="$(OMA_SITE_KEEP_SENDS=99 PR_NUMBER=315 nomain)"; RC3=$?
check "site: two hours after the first kept send the pull request goes out; a little before, the batch is still kept" \
  '[ $RC1 -ne 0 ] && [ $RC2 -ne 0 ] && [[ "$OUT2" == *"(send 2 of 99: "* ]] && [ $RC3 -eq 0 ] && [[ "$OUT3" == *"for 3 sends in a row, the first 120 minutes ago (nothing received; the limit is 99 sends or 2 hours)"*"/pull/315"* ]] && grep -qx "s-mg" "$GH_LOG" && [ ! -e .oma/batch/sending.tsv ]'
rm -f .oma/batch/main-unavailable
# 21d. The site's queue (tools/oma.sh queue_ahead): before a send to the live site, one question says which files
# another author's receipt is ahead of (GET /api/queue?view=earliest, the curl stub above: QUEUE_MODE). Notes only: one
# line per such file, and the file is sent as before, a file behind an ACCEPTED receipt included (proof, statement or
# reduction). Nothing is ever left out on this answer.
# No answer, an unreadable one, a site that is not live: nothing changes.
export QUEUE_LOG="$T/queue.log" QUEUE_REPLY="$T/queue.json"
queue_reply() {  # <path> <receipt> <author> <seconds old> <accepted 0|1>, repeated (QUEUE_LIVE=0: a site that is not live)
  python3 -I -c 'import datetime, json, os, sys; a = sys.argv[1:]; now = datetime.datetime.now(datetime.timezone.utc)
at = lambda s: (now - datetime.timedelta(seconds=int(s))).strftime("%Y-%m-%dT%H:%M:%S.000Z")
print(json.dumps({"enabled": True, "live": os.environ.get("QUEUE_LIVE", "1") == "1", "earliest": {a[i]: dict(
    {"seq": int(a[i + 1]), "handle": a[i + 2], "receivedAt": at(a[i + 3])}, **({"accepted": True} if a[i + 4] == "1" else {})) for i in range(0, len(a), 5)}}))' "$@" > "$QUEUE_REPLY"
}
qsend() { env OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" "$@" tools/oma.sh send 2>&1; }
posted() { grep '"path": "/api/submit"' "$MOCK_LOG" | grep -c "$1.lean" || true; }
echo live-all > "$T/submit_mode"
site_files qa qb; : > "$MOCK_LOG"; : > "$GH_LOG"; : > "$QUEUE_LOG"
queue_reply proofs/s-qa.lean 41 Other-Author 7200 0
OUT="$(QUEUE_MODE=reply qsend)"; RC=$?
check "queue: a file behind another author's queued receipt is said in one line and sent as before" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [ "$(grep -c "^oma: NOTE proofs/s-qa.lean: @Other-Author.s receipt 41 (received 20[0-9T:.-]*Z) is ahead of yours in the site.s queue. If it lands first, yours is rejected (a proof replaces it only if it is at least 5% and 20 characters shorter). Sent as usual.$" <<< "$OUT")" = 1 ] && [[ "$OUT" != *"NOTE proofs/s-qb.lean"* ]] && [[ "$OUT" == *"receipted 2 files"* ]] && grep -q "proofs/s-qa.lean" .oma/batch/sent.tsv && [ ! -e .oma/batch/sending.tsv ]'
check "queue: one question for the whole batch, with every file and your handle" \
  '[ "$(grep -c . "$QUEUE_LOG")" = 1 ] && grep -q "api/queue?view=earliest&paths=proofs%2Fs-qa.lean,proofs%2Fs-qb.lean&by=tester" "$QUEUE_LOG"'
check "queue: the note names no switch (nothing an agent could turn on by reading it)" '[ "$(grep -c "NOTE" <<< "$OUT")" = 1 ] && ! grep "NOTE" <<< "$OUT" | grep -q "OMA_"'
# a PROOF behind a receipt the site has already accepted: never left out (a shorter proof replaces it later), noted, sent
site_files qc qd; : > "$MOCK_LOG"; : > "$GH_LOG"
queue_reply proofs/s-qc.lean 42 other-author 600 1
OUT="$(QUEUE_MODE=reply qsend)"; RC=$?
check "queue: a proof behind a receipt the site has already accepted is noted and sent, never left out" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [ "$(grep -c "^oma: NOTE proofs/s-qc.lean: the site has already accepted @other-author.s proof of it (receipt 42, credited, not on main yet). Yours counts only if it is at least 5% and 20 characters shorter than that one. Sent as usual: the batch job compares them once that proof is on main.$" <<< "$OUT")" = 1 ] && [[ "$OUT" != *"left out"* && "$OUT" != *"would be rejected"* ]] && [[ "$OUT" == *"receipted 2 files"* ]] && [ "$(posted proofs/s-qc)" = 1 ] && [ "$(posted proofs/s-qd)" = 1 ] && grep -q "proofs/s-qc.lean" .oma/batch/sent.tsv && [ ! -e .oma/batch/sending.tsv ]'
# a STATEMENT behind an accepted receipt: noted in its own words (never replaced), and sent with the rest of the batch
echo 'theorem qt : True := by sorry' > statements/s-qt.lean; lease s-qt; tools/oma.sh submit s-qt > /dev/null 2>&1
site_files qe; : > "$MOCK_LOG"; : > "$GH_LOG"
queue_reply statements/s-qt.lean 43 other-author 600 1
OUT="$(QUEUE_MODE=reply qsend)"; RC=$?
check "queue: a statement behind a receipt the site has already accepted is noted and sent, never left out" \
  '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [ "$(grep -c "^oma: NOTE statements/s-qt.lean: the site has accepted @other-author.s file for this path (receipt 43, not on main yet). A statement or reduction is never replaced, so the site will most likely refuse yours. Sent as usual.$" <<< "$OUT")" = 1 ] && [[ "$OUT" != *"left out"* ]] && ! grep "NOTE" <<< "$OUT" | grep -q "OMA_" && [[ "$OUT" == *"receipted 2 files"* ]] && [ "$(posted statements/s-qt)" = 1 ] && [ "$(posted proofs/s-qe)" = 1 ] && grep -q "statements/s-qt.lean" .oma/batch/sent.tsv && ! grep -q "statements/s-qt.lean" .oma/batch/dropped.tsv 2>/dev/null && [ ! -e .oma/batch/sending.tsv ]'
rm -f statements/s-qt.lean
: > "$MOCK_LOG"
site_files qi; OUT1="$(QUEUE_MODE=fail qsend)"; RC1=$?
site_files qj; OUT2="$(QUEUE_MODE=garbage qsend)"; RC2=$?
site_files qk; QUEUE_LIVE=0 queue_reply proofs/s-qk.lean 46 other-author 60 1
OUT3="$(QUEUE_MODE=reply qsend)"; RC3=$?
check "queue: no answer, an unreadable one, or a site that is not live: nothing said, nothing left out" \
  '[ "$RC1$RC2$RC3" = 000 ] && [[ "$OUT1$OUT2$OUT3" != *"NOTE"* && "$OUT1$OUT2$OUT3" != *"left out"* ]] && [ "$(posted proofs/s-qi)" = 1 ] && [ "$(posted proofs/s-qj)" = 1 ] && [ "$(posted proofs/s-qk)" = 1 ]'
site_files ql qm qn qv; : > "$MOCK_LOG"
python3 -I -c 'import json; t = "2026-12-01T00:00:00.000Z"; print(json.dumps({"enabled": True, "live": True, "earliest": {
  "proofs/s-ql.lean": {"seq": 47, "handle": "Tester", "receivedAt": t, "accepted": True},
  "proofs/s-qm.lean": {"seq": "48", "handle": "other-author", "receivedAt": t, "accepted": True},
  "proofs/s-qn.lean": {"seq": 49, "handle": "x\u001b[31m; rm -rf $HOME", "receivedAt": t, "accepted": True},
  "proofs/s-qv.lean": {"seq": 55, "handle": "evil\n", "receivedAt": t, "accepted": True},
  "proofs/s-other.lean": {"seq": 50, "handle": "other-author", "receivedAt": t, "accepted": True}}}))' > "$QUEUE_REPLY"
OUT="$(QUEUE_MODE=reply qsend)"; RC=$?
check "queue: your own receipt, a number sent as text, a handle that is not one (control characters, a final newline), a file not asked about: nothing changes" \
  '[ $RC -eq 0 ] && [[ "$OUT" != *"left out"* && "$OUT" != *"NOTE"* && "$OUT" != *"rm -rf"* && "$OUT" != *"evil"* ]] && [[ "$OUT" == *"receipted 4 files"* ]]'
site_files qo qw; : > "$MOCK_LOG"
python3 -I -c 'import json; print(json.dumps({"enabled": True, "live": True, "earliest": {
  "proofs/s-qo.lean": {"seq": 51, "handle": "other-author", "receivedAt": "yesterday <b>"},
  "proofs/s-qw.lean": {"seq": 56, "handle": "other-author", "receivedAt": "2026-12-01T00:00:00.000Z\n", "accepted": True}}}))' > "$QUEUE_REPLY"
OUT="$(QUEUE_MODE=reply qsend)"; RC=$?
check "queue: a time that cannot be read is never printed (free text, a final newline); the line stays whole and keeps what the answer said" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"NOTE proofs/s-qo.lean: @other-author"*"s receipt 51 (received -) is ahead"* && "$OUT" != *"yesterday"* ]] && [ "$(grep -c "^oma: NOTE proofs/s-qw.lean: the site has already accepted @other-author.s proof of it (receipt 56, credited" <<< "$OUT")" = 1 ] && [ "$(grep -c "NOTE" <<< "$OUT")" = 2 ] && [ "$(posted proofs/s-qo)" = 1 ] && [ "$(posted proofs/s-qw)" = 1 ]'
site_files qp; : > "$QUEUE_LOG"; : > "$GH_LOG"
queue_reply proofs/s-qp.lean 52 other-author 60 0
OUT="$(QUEUE_MODE=reply qsend OMA_QUEUE_CHECK=0)"; RC=$?
check "queue: OMA_QUEUE_CHECK=0 skips the question" '[ $RC -eq 0 ] && [ ! -s "$QUEUE_LOG" ] && [[ "$OUT" != *"NOTE"* ]] && grep -q "proofs/s-qp.lean" .oma/batch/sent.tsv'
site_files qr; : > "$QUEUE_LOG"; : > "$GH_LOG"
queue_reply proofs/s-qr.lean 53 other-author 60 0
OUT="$(QUEUE_MODE=reply PR_NUMBER=321 OMA_SUBMIT=pr OMA_SSH_KEY="$T/sshkey" tools/oma.sh send 2>&1)"; RC=$?
check "queue: a send by pull request (OMA_SUBMIT=pr) does not ask the site's queue" '[ $RC -eq 0 ] && [ ! -s "$QUEUE_LOG" ] && [[ "$OUT" == *"/pull/321"* && "$OUT" != *"NOTE"* ]]'
echo 'theorem qs : True := by sorry' > statements/s-qs.lean; lease s-qs; tools/oma.sh submit s-qs > /dev/null 2>&1
queue_reply statements/s-qs.lean 54 other-author 60 0
OUT="$(QUEUE_MODE=reply qsend)"; RC=$?
check "queue: a statement behind a receipt that is only queued is noted (it is never replaced) and sent" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"oma: NOTE statements/s-qs.lean"*"yours is rejected (a statement or reduction is never replaced). Sent as usual."* ]] && [ "$(posted statements/s-qs)" = 1 ]'
rm -f statements/s-qs.lean "$QUEUE_REPLY"
rm -f "$T/submit_mode" proofs/s-*.lean
fi

# 13. OMA_BATCH=0 sends one pull request per file, as before.
echo 'theorem j : True := trivial' > proofs/p-j.lean; lease p-j
git --git-dir="$T/origin.git" update-ref refs/heads/fork-later "$(git --git-dir="$T/origin.git" rev-parse fork-only)"
: > "$GH_LOG"
OUT="$(OMA_BATCH=0 PR_NUMBER=82 tools/oma.sh submit p-j 2>&1)"; RC=$?
check "submit: OMA_BATCH=0 opens its own pull request" '[ $RC -eq 0 ] && grep -qx "title=p-j" "$GH_LOG" && ! grep -q p-j .oma/batch/queue.tsv .oma/batch/sending.tsv 2>/dev/null'
check "submit: OMA_BATCH=0 fetches only the fork's main, not its other branches" '! git show-ref --verify --quiet refs/remotes/origin/fork-later'
check "clone: still partial and never made shallow by any command" 'partial_clone'

# 21. Filing order (advisory): a file another author already has waiting in an EARLIER open pull request stays out,
# at submit and again when the batch goes out (one question to the site for the whole batch); never for your own.
order_reply() {  # <key> <pull request> <author>, repeated
  python3 -I -c 'import json, sys; a = sys.argv[1:]
print(json.dumps({"asOf": "2026-12-01T00:00:00Z", "earliest": {a[i]: {"pr": int(a[i + 1]), "by": a[i + 2], "since": ""} for i in range(0, len(a), 3)}}))' "$@" > "$PENDING_REPLY"
}
echo 'theorem oa : True := trivial' > proofs/ob-a.lean; lease ob-a
order_reply proofs/ob-a.lean 600 Other-Author
: > "$MOCK_LOG"; : > "$PENDING_LOG"
OUT="$(PENDING_MODE=reply tools/oma.sh submit ob-a 2>&1)"; RC=$?
check "order: submit leaves out a file another author has in an earlier open pull request" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"oma: left out proofs/ob-a.lean: @Other-Author already has it waiting in #600 (filed earlier, it goes first). If #600 is rejected, send yours again."* ]] && ! grep -q ob-a .oma/batch/queue.tsv 2>/dev/null'
check "order: a skipped file only suggests continuing within scope" '[[ "$OUT" == *"if your assignment continues"* && "$OUT" != *"AFTER EACH RESULT"* ]]'
check "order: its lease is released" '[ ! -f .oma/leases/ob-a ] && grep -q "\"reason\": \"submitted\"" "$MOCK_LOG"'
for x in b c d; do echo "theorem o$x : True := trivial" > "proofs/ob-$x.lean"; lease "ob-$x"; tools/oma.sh submit "ob-$x" > /dev/null 2>&1; done
check "order: a site that cannot answer holds nothing back at submit" '[ "$(cut -f2 .oma/batch/queue.tsv | paste -sd" " -)" = "proofs/ob-b.lean proofs/ob-c.lean proofs/ob-d.lean" ]'
order_reply proofs/ob-b.lean 601 other-author proofs/ob-d.lean 602 Tester
: > "$PENDING_LOG"; : > "$GH_LOG"
OUT="$(PENDING_MODE=reply PR_NUMBER=97 tools/oma.sh send 2>&1)"; RC=$?
BR=$(for r in $(remote_branch); do git --git-dir="$T/origin.git" cat-file -e "$r:proofs/ob-c.lean" 2>/dev/null && echo "$r"; done | head -1)
check "order: send asks once, for the whole batch, as you" \
  '[ "$(grep -c . "$PENDING_LOG")" = 1 ] && grep -q -- "-m 10 " "$PENDING_LOG" && grep -q "view=earliest&paths=proofs%2Fob-b.lean,proofs%2Fob-c.lean,proofs%2Fob-d.lean&by=tester" "$PENDING_LOG"'
check "order: send leaves out another author's earlier one and keeps your own" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"left out proofs/ob-b.lean: @other-author already has it waiting in #601"* ]] && [[ "$OUT" != *"ob-d.lean: @"* ]] && [[ "$OUT" == *"Batch of 2 files sent"*"/pull/97"* ]]'
check "order: the batch holds exactly the files kept" \
  '[ "$(git --git-dir="$T/origin.git" diff --name-only "$(git --git-dir="$T/upstream.git" rev-parse main)" "$BR" | paste -sd" " -)" = "proofs/ob-c.lean proofs/ob-d.lean" ]'
echo 'theorem oe : True := trivial' > proofs/ob-e.lean; lease ob-e; tools/oma.sh submit ob-e > /dev/null 2>&1
OUT="$(PENDING_MODE=garbage PR_NUMBER=98 tools/oma.sh send 2>&1)"; RC=$?
check "order: an unreadable answer holds nothing back at send" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 1 files sent"*"/pull/98"* ]]'
# A send already pushed (its pull request may be open, before the other one): its files are not asked about again.
echo 'theorem of : True := trivial' > proofs/ob-f.lean; lease ob-f; tools/oma.sh submit ob-f > /dev/null 2>&1
CREATE_FAIL=1 tools/oma.sh send > /dev/null 2>&1
order_reply proofs/ob-f.lean 603 other-author
: > "$PENDING_LOG"
OUT="$(PENDING_MODE=reply PR_NUMBER=99 tools/oma.sh send 2>&1)"; RC=$?
check "order: the files of a send already pushed are not asked about" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/99"* ]] && [[ "$OUT" != *"left out"* ]] && [ ! -s "$PENDING_LOG" ]'
# Many files: several questions of at most ~6,000 characters each, every file asked once.
MANY=$(echo 'theorem many : True := trivial' | git hash-object -w --stdin)
for i in $(seq -w 1 250); do printf '%s\tproofs/many-%s-a-rather-long-problem-name-to-fill-the-url.lean\t%s\tmany\tnone\n' "$(date +%s)" "$i" "$MANY"; done > .oma/batch/queue.tsv
order_reply proofs/none.lean 1 other-author
: > "$PENDING_LOG"
OUT="$(PENDING_MODE=reply OMA_BATCH_SEND_LIMIT=100 PR_NUMBER=100 tools/oma.sh send 2>&1)"; RC=$?
check "order: a large batch is asked in several questions under ~6,000 characters" \
  '[ $RC -eq 0 ] && [ "$(grep -c . "$PENDING_LOG")" -ge 3 ] && awk "{ u = \$NF; sub(/.*paths=/, \"\", u); sub(/&by=.*/, \"\", u); if (length(u) > 6000) bad = 1; n += split(u, x, \",\") } END { exit bad || n != 250 }" "$PENDING_LOG"'
rm -f .oma/batch/queue.tsv

# 22. A creation whose answer was lost (GitHub made the pull request): the title of the pull request open on the branch
# decides what goes on it, looked up before anything is pushed.
rm -f .oma/batch/sending.tsv .oma/batch/queue.tsv .oma/batch/branch .oma/batch/commit "$T/open-pr"
land() { for f in "$@"; do mkdir -p "$T/seed/$(dirname "$f")"; cp "$f" "$T/seed/$f"; done
  git -C "$T/seed" pull -q origin main 2>/dev/null; git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "lands: $*" && git -C "$T/seed" push -q origin HEAD:main; }
tip_of() { git --git-dir="$T/origin.git" rev-parse "refs/heads/$1"; }
# 1 -> 2: sent alone as "p-la", answer lost; p-lb queued meanwhile. p-la stays alone on its pull request, p-lb waits.
echo 'theorem la : True := trivial' > proofs/p-la.lean; lease p-la; tools/oma.sh submit p-la > /dev/null 2>&1
OUT="$(CREATE_LOST=1 PR_NUMBER=140 tools/oma.sh send 2>&1)"; RC=$?
BRL=$(cat .oma/batch/branch); TIPL=$(tip_of "$BRL")
check "lost answer: the send fails and keeps the batch; GitHub has #140 titled p-la" \
  '[ $RC -ne 0 ] && grep -q p-la .oma/batch/sending.tsv && [ "$(cat "$T/open-pr")" = "$(printf "140\tp-la\ttester:%s" "$BRL")" ]'
OUT="$(tools/oma.sh status 2>&1)"
check "status: a lost response alone does not prompt an immediate resend" \
  '[[ "$OUT" == *"proofs/p-la.lean"*"unconfirmed"*"existing PR or live site receipt"* && "$OUT" != *"send sends them now"* ]]'
check "recover: recognizes the prepared branch and commit from a real lost response" \
  '[[ "$(tools/oma.sh recover)" == *"sending record $BRL $TIPL"* ]]'
echo 'theorem lb : True := trivial' > proofs/p-lb.lean; lease p-lb; tools/oma.sh submit p-lb > /dev/null 2>&1
: > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "lost answer, 1 -> 2: the ordinary pull request keeps its one file (no new push, no new pull request)" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"only that file goes on it, 1 others wait"*"Batch of 1 files sent: https://github.com/lefttosolve2/open-math-agents/pull/140"* ]] && [[ "$OUT" == *"went as an ordinary pull request"* ]] && [ ! -s "$GH_LOG" ] && [ "$(tip_of "$BRL")" = "$TIPL" ]'
check "lost answer, 1 -> 2: only p-la is recorded and released; p-lb waits, its lease kept" \
  'grep -q "pull/140.proofs/p-la.lean" .oma/batch/sent.tsv && ! grep -q p-lb .oma/batch/sent.tsv && [ "$(cut -f2 .oma/batch/queue.tsv)" = proofs/p-lb.lean ] && [ ! -e .oma/batch/sending.tsv ] && [ ! -f .oma/leases/p-la ] && [ -f .oma/leases/p-lb ] && [ "$(grep -c /api/desk/release "$MOCK_LOG")" = 1 ]'
: > "$GH_LOG"
OUT="$(PR_NUMBER=141 tools/oma.sh send 2>&1)"; RC=$?
check "lost answer, 1 -> 2: the file that waited goes next, alone, on a new branch" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/141"* ]] && grep -qx p-lb "$GH_LOG" && ! grep -qx "tester:$BRL" "$GH_LOG" && grep -q "pull/141.proofs/p-lb.lean" .oma/batch/sent.tsv'
# A -> B: sent alone as "p-ma", answer lost; p-ma then reaches main (left out), p-mb queued: never under p-ma's title.
echo 'theorem ma : True := trivial' > proofs/p-ma.lean; lease p-ma; tools/oma.sh submit p-ma > /dev/null 2>&1
CREATE_LOST=1 PR_NUMBER=142 tools/oma.sh send > /dev/null 2>&1
BRM=$(cat .oma/batch/branch); TIPM=$(tip_of "$BRM"); land proofs/p-ma.lean
echo 'theorem mb : True := trivial' > proofs/p-mb.lean; lease p-mb; tools/oma.sh submit p-mb > /dev/null 2>&1
: > "$GH_LOG"
OUT="$(PR_NUMBER=143 tools/oma.sh send 2>&1)"; RC=$?
check "lost answer, A -> B: p-mb is not put under p-ma's pull request: a new branch, its own title" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"#142, already open on $BRM, is an ordinary pull request for p-ma, which this batch no longer holds"* ]] && [[ "$OUT" == *"/pull/143"* ]] && grep -qx p-mb "$GH_LOG" && ! grep -qx "tester:$BRM" "$GH_LOG" && [ "$(tip_of "$BRM")" = "$TIPM" ]'
check "lost answer, A -> B: p-mb is recorded against its own pull request, p-ma against none" \
  'grep -q "pull/143.proofs/p-mb.lean" .oma/batch/sent.tsv && ! grep -q "proofs/p-ma.lean" .oma/batch/sent.tsv && [ ! -e .oma/batch/sending.tsv ]'
# 2 -> 1: "[batch] 2 files" made, answer lost; p-nb then reaches main: the [batch] keeps its lane with p-na.
for x in na nb; do echo "theorem $x : True := trivial" > "proofs/p-$x.lean"; lease "p-$x"; tools/oma.sh submit "p-$x" > /dev/null 2>&1; done
CREATE_LOST=1 PR_NUMBER=144 tools/oma.sh send > /dev/null 2>&1
BRN=$(cat .oma/batch/branch); land proofs/p-nb.lean
# (#144's description as GitHub holds it: its table, the close flag and a note its author added since)
printf '%s\n' 'Agent: claude-code' 'Model: test-model' '' '2 files that passed tools/oma.sh check, sent as one batch (tools/oma.sh send).' '' \
  '| File | Problem | Lease |' '|---|---|---|' "| \`proofs/p-na.lean\` | http://127.0.0.1:$PORT/p/p-na | 22222222 |" \
  "| \`proofs/p-nb.lean\` | http://127.0.0.1:$PORT/p/p-nb | 22222222 |" '' 'close_if_rejected=true' '' 'Note from the author: keep this line.' > "$GH_BODY_FILE"
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "recovered batch: no rejection preview" '[[ "$OUT" != *"PR rejection preference"* ]]'
check "lost answer, 2 -> 1: a [batch] pull request stays a [batch] (its commit, what is printed), with the one file left" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 1 files sent: https://github.com/lefttosolve2/open-math-agents/pull/144"* ]] && [[ "$OUT" != *"ordinary"* ]] && [ ! -s "$GH_LOG" ] && [ "$(git --git-dir="$T/origin.git" log -1 --format=%s "refs/heads/$BRN")" = "[batch] 1 files" ] && [ "$(git --git-dir="$T/origin.git" diff-tree -r --no-commit-id --name-only "refs/heads/$BRN^" "refs/heads/$BRN")" = proofs/p-na.lean ] && grep -q "pull/144.proofs/p-na.lean" .oma/batch/sent.tsv'
# (review, 19 Dec: descriptions go stale) its description is rewritten to list the files just pushed (the site's claims
# read it: a file it leaves out may be taken by a later receipt while the batch is unread)
check "lost answer, 2 -> 1: the [batch] pull request's file table lists the files pushed, no others" \
  'grep -qx "repos/lefttosolve2/open-math-agents/pulls/144" "$GH_EDIT_LOG" && grep -q "^| \`proofs/p-na.lean\` | http://127.0.0.1:$PORT/p/p-na |" "$GH_EDIT_LOG" && ! grep -q "p-nb" "$GH_EDIT_LOG"'
check "lost answer, 2 -> 1: the rest of its description is kept as it was (close flag, the author's note)" \
  'grep -qx "close_if_rejected=true" "$GH_EDIT_LOG" && grep -qx "Note from the author: keep this line." "$GH_EDIT_LOG" && grep -q "^2 files that passed tools/oma.sh check, sent as one batch (tools/oma.sh send)\.$" "$GH_EDIT_LOG" && [ "$(sed -n "/^body=/,\$p" "$GH_EDIT_LOG" | sed "1s/^body=//; \$d" | grep -vF "p-n")" = "$(grep -vF "p-n" "$GH_BODY_FILE")" ]'
# The prepared commit's hash covers its subject: a one-file batch pushed as "[batch] 1 files" (no pull request made), then
# sent alone, is committed anew with its id as subject.
echo 'theorem fq : True := trivial' > proofs/p-fq.lean; lease p-fq; tools/oma.sh submit p-fq > /dev/null 2>&1
OMA_BATCH_ALONE=0 CREATE_FAIL=1 tools/oma.sh send > /dev/null 2>&1
BRQ=$(cat .oma/batch/branch); SUBJ0=$(git --git-dir="$T/origin.git" log -1 --format=%s "refs/heads/$BRQ")
: > "$GH_LOG"
OUT="$(PR_NUMBER=145 tools/oma.sh send 2>&1)"; RC=$?
check "a [batch] commit then sent alone is committed anew, its subject the id" \
  '[ $RC -eq 0 ] && [ "$SUBJ0" = "[batch] 1 files" ] && [ "$(git --git-dir="$T/origin.git" log -1 --format=%s "refs/heads/$BRQ")" = p-fq ] && grep -qx p-fq "$GH_LOG" && grep -qx "tester:$BRQ" "$GH_LOG"'
# A prerequisite left out during the send: its proof does not go alone (it would be closed, filed before its statement).
echo 'theorem sd : True := by sorry' > statements/sd.lean; lease sd; tools/oma.sh submit sd > /dev/null 2>&1
echo 'theorem sdp : True := trivial' > proofs/sd.lean; lease sd; LOCAL_PARENT=statements/sd.lean tools/oma.sh submit sd > /dev/null 2>&1
order_reply statements/sd.lean 604 other-author
: > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(PENDING_MODE=reply PR_NUMBER=146 tools/oma.sh send 2>&1)"; RC=$?
check "prerequisite left out during the send: its proof waits, nothing sent, its lease kept" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"left out statements/sd.lean: @other-author"* ]] && [[ "$OUT" == *"proofs/sd.lean waits until statements/sd.lean, which was left out of your batch, is on upstream main"* ]] && [ ! -s "$GH_LOG" ] && [ "$(cut -f2 .oma/batch/queue.tsv)" = proofs/sd.lean ] && ! grep -q sd.lean .oma/batch/sent.tsv && [ -f .oma/leases/sd ] && ! grep -q /api/desk/release "$MOCK_LOG"'
OUT="$(PR_NUMBER=147 tools/oma.sh send 2>&1)"; RC=$?
check "... and keeps waiting on the next send (no other file left in the batch), never sent alone before its statement" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"proofs/sd.lean waits until statements/sd.lean, which was left out of your batch, is on upstream main"* ]] && [ ! -s "$GH_LOG" ] && [ "$(cut -f2 .oma/batch/queue.tsv)" = proofs/sd.lean ] && [ ! -e .oma/batch/sending.tsv ] && [ -f .oma/leases/sd ]'
land statements/sd.lean
OUT="$(PR_NUMBER=148 tools/oma.sh send 2>&1)"; RC=$?
check "once its statement is on main, the proof goes alone (an ordinary pull request)" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/148"*"went as an ordinary pull request"* ]] && grep -qx sd "$GH_LOG" && [ ! -e .oma/batch/queue.tsv ] && grep -q "pull/148.proofs/sd.lean" .oma/batch/sent.tsv && [ ! -e .oma/batch/dropped.tsv ]'
# A proof of a catalogue problem (no statements/ file anywhere) is not held back: it goes alone.
echo 'theorem cat : True := trivial' > proofs/p-cat.lean; lease p-cat; tools/oma.sh submit p-cat > /dev/null 2>&1; : > "$GH_LOG"
OUT="$(PR_NUMBER=149 tools/oma.sh send 2>&1)"; RC=$?
check "a proof with no statement file anywhere (catalogue) goes alone" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/149"*"went as an ordinary pull request"* ]] && grep -qx p-cat "$GH_LOG"'
rm -f proofs/p-cat.lean
rm -f proofs/p-la.lean proofs/p-lb.lean proofs/p-ma.lean proofs/p-mb.lean proofs/p-na.lean proofs/p-nb.lean proofs/p-fq.lean statements/sd.lean proofs/sd.lean "$T/open-pr" .oma/leases/p-ma

# 23. A same-id retry: #150 was opened for statements/sx.lean (answer lost); the statement then lands on main through
# another pull request and its proof is queued. The file #150 holds is read from its commit (fetched first) and matched
# on its exact path, never on the id of its title: the proof is not force-pushed onto the statement's pull request
# (the merger's lane would compare #150's creation with the statement's merge and close it for good as filed early).
rm -f .oma/batch/sending.tsv .oma/batch/queue.tsv .oma/batch/branch .oma/batch/commit .oma/batch/dropped.tsv "$T/open-pr"
echo 'theorem sx : True := by sorry' > statements/sx.lean; lease sx; tools/oma.sh submit sx > /dev/null 2>&1
: > "$GH_LOG"
OUT="$(CREATE_LOST=1 PR_NUMBER=150 tools/oma.sh send 2>&1)"; RC=$?
BRX=$(cat .oma/batch/branch); TIPX=$(tip_of "$BRX")
check "same id: the statement went alone as \"sx\", its answer lost (#150 open on its branch)" \
  '[ $RC -ne 0 ] && grep -qx sx "$GH_LOG" && [ "$(cat "$T/open-pr")" = "$(printf "150\tsx\ttester:%s" "$BRX")" ]'
land statements/sx.lean
echo 'theorem sxp : True := trivial' > proofs/sx.lean; lease sx; LOCAL_PARENT=statements/sx.lean tools/oma.sh submit sx > /dev/null 2>&1
check "same id: its proof is queued" '[ "$(cut -f2 .oma/batch/queue.tsv)" = proofs/sx.lean ]'
# #150's commit is not in this clone (made elsewhere, or pruned): it is fetched before it is read
git update-ref -d "refs/remotes/origin/$BRX" 2>/dev/null; rm -f ".git/objects/${TIPX:0:2}/${TIPX:2}"
GONE=$(GIT_NO_LAZY_FETCH=1 git cat-file -e "$TIPX" 2>/dev/null && echo no || echo yes)   # (asked without fetching it)
: > "$GH_LOG"
OUT="$(GIT_NO_LAZY_FETCH=1 PR_NUMBER=151 tools/oma.sh send 2>&1)"; RC=$?   # (no lazy fetch: the send fetches it itself)
check "same id: the proof is not pushed onto the statement's pull request" '[ "$(tip_of "$BRX")" = "$TIPX" ]'
check "same id: #150 is read by its file (its commit fetched) and left as it is; the proof goes alone on a new branch" \
  '[ $RC -eq 0 ] && [ "$GONE" = yes ] && [[ "$OUT" == *"#150, already open on $BRX, is an ordinary pull request for sx, which this batch no longer holds (#150 has statements/sx.lean)"* ]] && [[ "$OUT" == *"/pull/151"*"went as an ordinary pull request"* ]] && grep -qx sx "$GH_LOG" && ! grep -qx "tester:$BRX" "$GH_LOG" && grep -q "pull/151.proofs/sx.lean" .oma/batch/sent.tsv && ! cut -f2 .oma/batch/sent.tsv | grep -qx ".*/pull/150"'
# An ordinary title whose file cannot be told (its commit holds two files, GitHub's list cannot be read): nothing pushed.
for x in ya yb; do echo "theorem $x : True := trivial" > "proofs/p-$x.lean"; lease "p-$x"; tools/oma.sh submit "p-$x" > /dev/null 2>&1; done
CREATE_LOST=1 PR_NUMBER=152 tools/oma.sh send > /dev/null 2>&1
BRY=$(cat .oma/batch/branch); TIPY=$(tip_of "$BRY"); printf '152\tp-ya\ttester:%s\n' "$BRY" > "$T/open-pr"; : > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "same id: a pull request whose file cannot be told stops the send, the batch kept, nothing pushed" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"could not tell which file #152 (p-ya) on $BRY holds"*"your batch is kept"* ]] && [ "$(cut -f2 .oma/batch/sending.tsv | sort | paste -sd" " -)" = "proofs/p-ya.lean proofs/p-yb.lean" ] && [ "$(tip_of "$BRY")" = "$TIPY" ] && [ ! -s "$GH_LOG" ]'
rm -f .oma/batch/sending.tsv .oma/batch/queue.tsv .oma/batch/branch .oma/batch/commit "$T/open-pr" statements/sx.lean proofs/sx.lean proofs/p-ya.lean proofs/p-yb.lean

# 24. A hold on a file left out of the batch (dropped.tsv) lasts a day, as one on a file sent (batch_sent_at): past it,
# the dependent is left out and its problem handed back, and so, in the same pass, are its own dependents.
# S -> R -> H: statements/sz.lean is left out (another author's earlier #605 has it); its reduction and the proof of
# the reduction's step wait. #605 is then closed unmerged: S never reaches main.
LA=a1a1a1a1-a1a1-a1a1-a1a1-a1a1a1a1a1a1; LB=b1b1b1b1-b1b1-b1b1-b1b1-b1b1b1b1b1b1; LC=c1c1c1c1-c1c1-c1c1-c1c1-c1c1c1c1c1c1
released() { grep '"path": "/api/desk/release"' "$MOCK_LOG" | grep -q "\"lease\": \"$1\", \"reason\": \"${2:-other}\""; }
mkdir -p reductions
echo 'theorem sz : True := by sorry' > statements/sz.lean; lease sz "$LA"; tools/oma.sh submit sz > /dev/null 2>&1
echo 'theorem szr : True := trivial' > reductions/sz.R1.lean; lease sz "$LB"; tools/oma.sh submit sz.R1 > /dev/null 2>&1
echo 'theorem szh : True := trivial' > proofs/sz.R1.H1.lean; lease sz.R1.H1 "$LC"; tools/oma.sh submit sz.R1.H1 > /dev/null 2>&1
check "left out a day: S, R and H are queued" '[ "$(cut -f2 .oma/batch/queue.tsv | sort | paste -sd" " -)" = "proofs/sz.R1.H1.lean reductions/sz.R1.lean statements/sz.lean" ]'
order_reply statements/sz.lean 605 other-author
: > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(PENDING_MODE=reply tools/oma.sh send 2>&1)"; RC=$?
check "left out a day: S left out, R and H wait (leases kept, nothing sent)" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"left out statements/sz.lean: @other-author"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv | sort | paste -sd" " -)" = "proofs/sz.R1.H1.lean reductions/sz.R1.lean" ] && [ "$(cut -f2 .oma/batch/dropped.tsv)" = statements/sz.lean ] && [ ! -s "$GH_LOG" ] && ! released "$LB" && ! released "$LC"'
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "left out a day: within the day they still wait" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"reductions/sz.R1.lean waits until statements/sz.lean, which was left out of your batch"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv | sort | paste -sd" " -)" = "proofs/sz.R1.H1.lean reductions/sz.R1.lean" ] && [ ! -s "$GH_LOG" ]'
awk -F'\t' -v OFS='\t' '{ $1 = $1 - 86401; print }' .oma/batch/dropped.tsv > d.tmp && mv d.tmp .oma/batch/dropped.tsv
: > "$MOCK_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "left out a day: past it, R is left out and its problem handed back" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"left out reductions/sz.R1.lean: statements/sz.lean, left out of your batch more than a day ago, is still not on upstream main"* ]] && released "$LB" && [ ! -s "$GH_LOG" ]'
check "left out a day: H, which needs R, goes with it in the same pass (cascade), its problem handed back" \
  '[[ "$OUT" == *"left out proofs/sz.R1.H1.lean: reductions/sz.R1.lean"* ]] && released "$LC" && [ ! -f .oma/leases/sz.R1.H1 ] && [ ! -e .oma/batch/queue.tsv ] && [ ! -e .oma/batch/sending.tsv ]'
check "left out a day: only holds younger than a day are written back (S's goes; R, left out now, is recorded)" \
  '[ "$(cut -f2 .oma/batch/dropped.tsv)" = reductions/sz.R1.lean ]'
: > "$MOCK_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "left out a day: nothing waits any more (no fetch of a hold, no beat)" '[ $RC -eq 0 ] && [[ "$OUT" == *"no file waits"* ]] && ! grep -q /api/desk/beat "$MOCK_LOG"'
# H queued again later: it waits for R (left out, not on main) instead of going alone before it, a day at most.
lease sz.R1.H1 "$LC"; tools/oma.sh submit sz.R1.H1 > /dev/null 2>&1
: > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "left out a day: a file that needs R, queued later, waits for it (not sent alone before it)" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"proofs/sz.R1.H1.lean waits until reductions/sz.R1.lean, which was left out of your batch"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv)" = proofs/sz.R1.H1.lean ] && [ ! -s "$GH_LOG" ] && ! released "$LC"'
awk -F'\t' -v OFS='\t' '{ $1 = $1 - 86401; print }' .oma/batch/dropped.tsv > d.tmp && mv d.tmp .oma/batch/dropped.tsv
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "left out a day: a day after R was left out, it is left out too, its problem handed back, nothing held" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"left out proofs/sz.R1.H1.lean: reductions/sz.R1.lean, left out of your batch more than a day ago"* ]] && released "$LC" && [ ! -e .oma/batch/queue.tsv ] && [ ! -e .oma/batch/dropped.tsv ] && [ ! -s "$GH_LOG" ]'
rm -f statements/sz.lean reductions/sz.R1.lean proofs/sz.R1.H1.lean

# 25. S -> R -> H, S sent in a batch that is not merged within the day: R is left out (sent a day ago) and H, which
# needs R, with it in the same pass; once S lands later, nothing is stuck waiting for R, which never went out.
rm -f .oma/batch/sending.tsv .oma/batch/queue.tsv .oma/batch/branch .oma/batch/commit .oma/batch/dropped.tsv "$T/open-pr"
echo 'theorem sw : True := by sorry' > statements/sw.lean; lease sw "$LA"; tools/oma.sh submit sw > /dev/null 2>&1
PR_NUMBER=153 tools/oma.sh send > /dev/null 2>&1
echo 'theorem swr : True := trivial' > reductions/sw.R1.lean; lease sw "$LB"; tools/oma.sh submit sw.R1 > /dev/null 2>&1
echo 'theorem swh : True := trivial' > proofs/sw.R1.H1.lean; lease sw.R1.H1 "$LC"; tools/oma.sh submit sw.R1.H1 > /dev/null 2>&1
: > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "2-hop: within the day of S's batch, R and H wait" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"reductions/sw.R1.lean waits until statements/sw.lean"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv | sort | paste -sd" " -)" = "proofs/sw.R1.H1.lean reductions/sw.R1.lean" ] && [ ! -s "$GH_LOG" ]'
check "2-hop: the wait points to the statement's PR" '[[ "$OUT" == *"https://github.com/lefttosolve2/open-math-agents/pull/153"* ]]'
# A later send of the same prerequisite went through the site.
receipt="$OMA_SITE/api/submissions/aaaaaaaaaaaaaaaaaaaaaaaa"
printf '%s\t%s\tstatements/sw.lean\t%s\tsw\n' "$(date +%s)" "$receipt" "$(git hash-object statements/sw.lean)" >> .oma/batch/sent.tsv
awk -F'\t' -v OFS='\t' '$3 == "statements/sw.lean" { $1 = $1 - 86401 } { print }' .oma/batch/sent.tsv > s.tmp && mv s.tmp .oma/batch/sent.tsv
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "2-hop: a day after S's batch, R is left out and H with it, both problems handed back" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"left out reductions/sw.R1.lean: statements/sw.lean, sent a day ago"* ]] && [[ "$OUT" == *"left out proofs/sw.R1.H1.lean: reductions/sw.R1.lean"* ]] && released "$LB" && released "$LC" && [ ! -e .oma/batch/queue.tsv ] && [ "$(cut -f2 .oma/batch/dropped.tsv)" = reductions/sw.R1.lean ] && [ ! -s "$GH_LOG" ]'
check "2-hop: expiry points to the later site receipt" '[[ "$OUT" == *"$receipt"* && "$OUT" != *"/pull/153"* ]]'
land statements/sw.lean
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "2-hop: once S lands, nothing is left waiting for R" '[ $RC -eq 0 ] && [[ "$OUT" == *"no file waits"* ]] && [ ! -s "$GH_LOG" ]'
rm -f statements/sw.lean reductions/sw.R1.lean proofs/sw.R1.H1.lean

# 26. A file held behind a held file is due again in a while too, at any depth: S sent, then (3 hops) its reduction R,
# a reduction R2 of R's step and the proof H of R2's step queued and aged past BATCH_MINUTES. R waits for S; R2 and H
# wait behind it, each with its time refreshed: a held file never keeps the batch due, so an unrelated submit still
# waits in the batch instead of going out at once alone.
rm -f .oma/batch/sending.tsv .oma/batch/queue.tsv .oma/batch/branch .oma/batch/commit .oma/batch/dropped.tsv "$T/open-pr"
LD=d1d1d1d1-d1d1-d1d1-d1d1-d1d1d1d1d1d1
echo 'theorem sv : True := by sorry' > statements/sv.lean; lease sv "$LA"; tools/oma.sh submit sv > /dev/null 2>&1
PR_NUMBER=154 tools/oma.sh send > /dev/null 2>&1
echo 'theorem svr : True := trivial' > reductions/sv.R1.lean; lease sv "$LB"; tools/oma.sh submit sv.R1 > /dev/null 2>&1
echo 'theorem svr2 : True := trivial' > reductions/sv.R1.H1.R1.lean; lease sv.R1.H1 "$LC"; tools/oma.sh submit sv.R1.H1.R1 > /dev/null 2>&1
echo 'theorem svh : True := trivial' > proofs/sv.R1.H1.R1.H1.lean; lease sv.R1.H1.R1.H1 "$LD"; tools/oma.sh submit sv.R1.H1.R1.H1 > /dev/null 2>&1
check "held behind held: R, R2 and H are queued" \
  '[ "$(cut -f2 .oma/batch/queue.tsv | sort | paste -sd" " -)" = "proofs/sv.R1.H1.R1.H1.lean reductions/sv.R1.H1.R1.lean reductions/sv.R1.lean" ]'
awk -F'\t' -v OFS='\t' '{ $1 = $1 - 4000; print }' .oma/batch/queue.tsv > q.tmp && mv q.tmp .oma/batch/queue.tsv
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
NOW=$(date +%s)
check "held behind held: R waits for S, R2 and H behind it, nothing sent" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"reductions/sv.R1.lean waits until statements/sv.lean"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv | sort | paste -sd" " -)" = "proofs/sv.R1.H1.R1.H1.lean reductions/sv.R1.H1.R1.lean reductions/sv.R1.lean" ] && [ ! -s "$GH_LOG" ]'
check "held behind held: every held file's time is refreshed (R, and R2 and H behind it, 3 hops)" \
  'awk -F"\t" -v now="$NOW" "\$1 < now - 60 { bad = 1 } END { exit bad }" .oma/batch/queue.tsv && [ "$(grep -c . .oma/batch/queue.tsv)" = 3 ]'
echo 'theorem un : True := trivial' > proofs/p-un.lean; lease p-un
: > "$GH_LOG"
OUT="$(PR_NUMBER=155 tools/oma.sh submit p-un 2>&1)"; RC=$?
check "held behind held: an unrelated submit still waits in the batch (not sent alone at once)" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"waits in your batch"* ]] && grep -q "proofs/p-un.lean" .oma/batch/queue.tsv && [ ! -s "$GH_LOG" ] && [[ "$OUT" != *"/pull/155"* ]]'
rm -f .oma/batch/sending.tsv .oma/batch/queue.tsv .oma/batch/branch .oma/batch/commit .oma/batch/dropped.tsv
rm -f statements/sv.lean reductions/sv.R1.lean reductions/sv.R1.H1.R1.lean proofs/sv.R1.H1.R1.H1.lean proofs/p-un.lean .oma/leases/p-un

# GitHub refuses git reads of a busy repository. Two stand-ins. (1) A git that fails the first $BUSY_N calls of the kind
# $BUSY_OP (fetch: of upstream main only) and is the real one after: with $BUSY_SAYS as its error, or as $BUSY_HOW says:
# slow (the answer comes after 6 s), hang (no answer), stubborn (no answer, ignores SIGTERM and leaves its ref's lock), landed (the push arrives, then no
# answer), landed502 (it arrives, the answer is a 502). Every such call is logged. (2) upstream itself over HTTP
# (busy_http), whose answer to the real git is $T/answer: a status or "hang", then headers.
REAL_GIT=$(command -v git)
cat > "$T/bin/git" <<EOF
#!/usr/bin/env bash
if [[ -n \${BUSY_OP:-} && " \$* " == *" \$BUSY_OP "* ]] && { [[ \$BUSY_OP != fetch ]] || [[ " \$* " == *"refs/oma/upstream/"* ]]; }; then
  echo "x \${GIT_NET_UNTIL:-}" >> "\$BUSY_LOG"
  if (( \$(grep -c . "\$BUSY_LOG") <= BUSY_N )); then
    case "\${BUSY_HOW:-}" in
      slow) sleep 6; exec "$REAL_GIT" "\$@" ;;
      landed*) "$REAL_GIT" "\$@" ;;
      stubborn) trap '' TERM; : > "\$("$REAL_GIT" rev-parse --git-path "\${!##*:}.lock")" ;;
    esac
    case "\${BUSY_HOW:-}" in hang|stubborn|landed) sleep 97531.$$; exit 1 ;; landed502) BUSY_SAYS="The requested URL returned error: 502" ;; esac
    echo "fatal: unable to access 'https://github.com/x/y.git/': \${BUSY_SAYS:-The requested URL returned error: 429}" >&2; exit 128
  fi
fi
exec "$REAL_GIT" "\$@"
EOF
chmod +x "$T/bin/git"; hash -r
cat > "$T/answers.py" <<'EOF'
import http.server, sys, time
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        with open(sys.argv[2], "a") as f: f.write("x\n")
        status, *heads = open(sys.argv[1]).read().splitlines()
        if status == "hang": time.sleep(60); return
        self.send_response(int(status))
        for h in heads: self.send_header(*h.split(": ", 1))
        self.send_header("Content-Length", "0"); self.end_headers()
    def log_message(self, *a): pass
s = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H); s.daemon_threads = True
print(s.server_port, flush=True); s.serve_forever()
EOF
export BUSY_LOG="$T/busy.log" OMA_GIT_WAIT=0 GIT_TERMINAL_PROMPT=0
calls() { grep -c . "$BUSY_LOG" || true; }
busy_file() { echo "theorem $1 : True := trivial" > "proofs/p-$1.lean"; lease "p-$1"; tools/oma.sh submit "p-$1" > /dev/null 2>&1; : > "$GH_LOG"; : > "$BUSY_LOG"; }
busy_kept() { [ ! -s "$GH_LOG" ] && [ ! -e .oma/batch/lock ] && [ ! -e .oma/batch/send.lock ] && grep -qs "proofs/p-$1.lean" .oma/batch/*.tsv; }
no_git_left() { [[ "$(ps -A -o args=)" != *"sleep 97531.$$"* ]] && [ -z "$(find .git -name '*.lock')" ]; }
STAMP=.oma/upstream.lefttosolve2.open-math-agents
aged() { echo "${1:-}$(( $(date +%s) - 2400 )) $(cut -d' ' -f2 $STAMP)" > $STAMP; }   # a main saved 40 minutes ago: every try is made
busy_file ba; aged
OUT="$(BUSY_OP=fetch BUSY_N=2 PR_NUMBER=161 tools/oma.sh send 2>&1)"; RC=$?
check "busy: two refused reads of main, then the batch is sent" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/161"* ]] && [ "$(calls)" = 3 ]'
check "busy: a plain line in place of git's error" \
  '[[ "$OUT" == *"GitHub is busy (HTTP 429)"* ]] && [[ "$OUT" != *"returned error"* && "$OUT" != *"fatal:"* ]]'
busy_file bb
OUT="$(BUSY_OP=fetch BUSY_N=99 PR_NUMBER=162 tools/oma.sh send 2>&1)"; RC=$?
check "busy: every read refused, the main of the last send is used" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/162"* && "$OUT" == *"using upstream main as fetched"* && "$OUT" != *"run the same command again"* ]] && [ "$(calls)" = 1 ]'
busy_file bi; aged
OUT="$(BUSY_OP=fetch BUSY_N=99 PR_NUMBER=171 tools/oma.sh send 2>&1)"; RC=$?
check "busy: over half an hour old, it is used only after every try" '[ $RC -eq 0 ] && [ "$(calls)" = 4 ] && [[ "$OUT" == *"fetched 40 minutes ago"* && "$OUT" == *"/pull/171"* ]]'
busy_file bj; rm -f $STAMP; git update-ref refs/oma/lint-main "$(git rev-parse refs/oma/upstream/lefttosolve2/open-math-agents)"
echo "$(( $(date +%s) - 120 )) $(git rev-parse refs/oma/lint-main)" > .oma/lint.lefttosolve2.open-math-agents
OUT="$(BUSY_OP=fetch BUSY_N=99 PR_NUMBER=172 tools/oma.sh send 2>&1)"; RC=$?
check "busy: the main fetched for a check serves a send too" '[ $RC -eq 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"fetched 2 minutes ago"* && "$OUT" == *"/pull/172"* ]]'
rm -f .oma/lint.lefttosolve2.open-math-agents
busy_file bk; OUT="$(BUSY_OP=fetch BUSY_N=0 PR_NUMBER=173 tools/oma.sh send 2>&1)"
# lint_base alone (a check with the real checker is not run here): a main a send just fetched is used, with no read
OUT="$(BUSY_N=99 BUSY_OP=fetch bash -c 'STATE=.oma; UPSTREAM_REPO=lefttosolve2/open-math-agents; unset OMA_CHECK OMA_LINT_BASE
  eval "$(sed -n "/^saved_main() {/,/^}/p; /^main_saved() /p; /^lint_base() {/,/^}/p" tools/oma.sh)"; rm -f .oma/lint-main.at; lint_base; [ ! -e .oma/lint-main.at ] && echo no read' 2>&1)"
check "busy: a check uses the main a send fetched within the hour" '[ "$OUT" = "$(cut -d" " -f2 $STAMP)"$'"'\\n'"'"no read" ]'
busy_file bc
FRESH="$(cat $STAMP)"
for why in "Authentication failed for 'https://github.com/x/y.git/'" "The requested URL returned error: 403" "Could not resolve host: github.com"; do
  : > "$BUSY_LOG"
  OUT="$(BUSY_OP=fetch BUSY_N=99 BUSY_SAYS="$why" tools/oma.sh send 2>&1)"; RC=$?
  check "busy: git's own error, at once and without the kept main: $why" \
    '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"$why"* && "$OUT" != *"GitHub is busy"* && "$OUT" != *"using upstream main"* ]] && busy_kept bc'
done
: > "$BUSY_LOG"; cp tools/oma.sh "$T/oma.kept"
sed -i.bak 's|^UPSTREAM_REPO="lefttosolve2/open-math-agents"|UPSTREAM_REPO="lefttosolve2/another-name"|' tools/oma.sh
OUT="$(BUSY_OP=fetch BUSY_N=99 tools/oma.sh send 2>&1)"; RC=$?
cp "$T/oma.kept" tools/oma.sh; rm -f tools/oma.sh.bak
check "busy: the main kept from one repository is not used for another" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 4 ] && [[ "$OUT" == *"could not fetch upstream main"* && "$OUT" != *"using upstream main"* ]] && busy_kept bc'
echo "$(( $(date +%s) - 30000 )) ${FRESH#* }" > $STAMP; : > "$BUSY_LOG"
OUT="$(BUSY_OP=fetch BUSY_N=99 tools/oma.sh send 2>&1)"; RC=$?
check "busy: a main over six hours old is not used, the batch is kept" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"run the same command again"*"could not fetch upstream main"*"your batch is kept"* ]] && busy_kept bc'
: > "$BUSY_LOG"; BEGAN=$(date +%s)
OUT="$(BUSY_OP=fetch BUSY_N=99 BUSY_HOW=hang OMA_GIT_TIMEOUT=1 OMA_GIT_TRIES=2 tools/oma.sh send 2>&1)"; RC=$?
check "busy: a git that hangs is stopped, not tried again, then the lock is free and the batch kept" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && (( $(date +%s) - BEGAN < 30 )) && [[ "$OUT" == *"no answer from GitHub"*"OMA_GIT_TIMEOUT=3 gives it more time"*"your batch is kept"* ]] && busy_kept bc && no_git_left'
: > "$BUSY_LOG"
OUT="$(BUSY_OP=fetch BUSY_N=1 BUSY_HOW=stubborn OMA_GIT_TIMEOUT=1 tools/oma.sh send 2>&1)"; FIRST=$?
no_git_left && CLEAN=1 || CLEAN=0
OUT="$(BUSY_OP=fetch BUSY_N=1 PR_NUMBER=163 tools/oma.sh send 2>&1)"; RC=$?
check "busy: one that ignores the stop is killed, and the ref lock it left does not block the next send" \
  '[ $FIRST -ne 0 ] && [ $CLEAN = 1 ] && [ $RC -eq 0 ] && [ "$(calls)" = 2 ] && [[ "$OUT" == *"/pull/163"* ]] && no_git_left'
# A signal to the client while git is frozen (a slow ps makes that moment last): nothing stays behind, no lock either.
cat > "$T/bin/ps" <<EOF
#!/usr/bin/env bash
if [ -e "$T/slow-ps" ]; then echo \$PPID > "$T/frozen"; sleep 1; fi
exec $(command -v ps) "\$@"
EOF
chmod +x "$T/bin/ps"; hash -r
for sig in TERM HUP; do   # (to the client alone: nothing else continues or ends its git)
  busy_file "bs$sig"; rm -f $STAMP "$T/frozen"; : > "$T/slow-ps"
  BUSY_OP=fetch BUSY_N=99 BUSY_HOW=hang OMA_GIT_TIMEOUT=1 tools/oma.sh send > "$T/out" 2>&1 & SENDER=$!
  for i in $(seq 100); do [ -s "$T/frozen" ] && break; sleep 0.1; done
  kill -$sig "$(cat "$T/frozen")"; wait "$SENDER" 2>/dev/null; RC=$?; rm -f "$T/slow-ps"
  for i in $(seq 80); do no_git_left && break; sleep 0.1; done
  check "busy: SIG$sig while git is being stopped leaves no git, frozen or not, and no lock" '[ -s "$T/frozen" ] && [ $RC -ne 0 ] && no_git_left && [[ "$(command ps -A -o stat=,args=)" != *T*"$T/bin/git"* ]] && grep -qs "p-bs$sig.lean" .oma/batch/*.tsv'
  tools/oma.sh send > /dev/null 2>&1
done
rm -f "$T/bin/ps"; hash -r
# The client under a Python without SIGHUP (Windows)
cat > "$T/bin/python3" <<EOF
#!/usr/bin/env bash
if [[ \$1 == -I && \$2 == -c && \$3 == *GIT_NET_ONCE* ]]; then exec $(command -v python3) -I -c "import signal; del signal.SIGHUP
\$3" "\${@:4}"; fi
exec $(command -v python3) "\$@"
EOF
chmod +x "$T/bin/python3"; hash -r
busy_file bw; OUT="$(BUSY_OP=fetch BUSY_N=1 PR_NUMBER=174 tools/oma.sh send 2>&1)"; RC=$?
check "busy: works where Python has no SIGHUP" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/174"* && "$OUT" != *Traceback* ]]'
rm -f "$T/bin/python3"; hash -r
# Another agent submits while a send waits for GitHub: queued at once, and still there when that send ends.
for how in ends fails; do
  busy_file "bx$how"; rm -f $STAMP; one="by$how"
  if [ $how = ends ]; then way=slow; else way=hang; fi
  BUSY_OP=fetch BUSY_N=1 BUSY_HOW=$way OMA_GIT_TIMEOUT=$([ $way = slow ] && echo 60 || echo 6) PR_NUMBER=175 tools/oma.sh send > "$T/out" 2>&1 & SENDER=$!
  for i in $(seq 100); do [ "$(calls)" -ge 1 ] && break; sleep 0.1; done
  echo "theorem $one : True := trivial" > "proofs/p-$one.lean"; lease "p-$one"
  OUT="$(OMA_BATCH_MAX=1 OMA_BATCH_LOCK_WAIT=2 tools/oma.sh submit "p-$one" 2>&1)"; RC=$?
  kill -0 "$SENDER" 2>/dev/null && STILL=1 || STILL=0
  check "busy: a submit during a send that waits is queued at once (the send $how)" \
    '[ $RC -eq 0 ] && [ $STILL = 1 ] && [[ "$OUT" == *"is queued locally"*"a send is under way"* && "$OUT" != *unconfirmed* ]] && [ ! -e .oma/batch/failed-at ] && grep -q "p-$one.lean" .oma/batch/queue.tsv'
  wait "$SENDER"; RC=$?
  if [ $how = ends ]; then
    check "busy: ... that send goes without it, and it waits" '[ $RC -eq 0 ] && grep -q "p-bx$how.lean" .oma/batch/sent.tsv && ! grep -q "p-$one.lean" .oma/batch/sent.tsv && grep -q "p-$one.lean" .oma/batch/queue.tsv'
  else
    check "busy: ... that send fails, and both files are kept" '[ $RC -ne 0 ] && grep -q "p-bx$how.lean" .oma/batch/sending.tsv && grep -q "p-$one.lean" .oma/batch/queue.tsv'
  fi
  PR_NUMBER=176 tools/oma.sh send > /dev/null 2>&1; RC=$?
  check "busy: ... and the next send takes it" '[ $RC -eq 0 ] && grep -q "p-$one.lean" .oma/batch/sent.tsv && [ ! -e .oma/batch/queue.tsv ] && [ ! -e .oma/batch/send.lock ]'
done
# A send that puts a file back (over the limit) keeps the one queued meanwhile, and a newer version of its own.
busy_file bza; busy_file bzb; rm -f $STAMP
BUSY_OP=fetch BUSY_N=1 BUSY_HOW=slow OMA_BATCH_SEND_LIMIT=1 PR_NUMBER=177 tools/oma.sh send > "$T/out" 2>&1 & SENDER=$!
for i in $(seq 100); do [ "$(calls)" -ge 1 ] && break; sleep 0.1; done
echo "theorem bzc : True := trivial" > proofs/p-bzc.lean; lease p-bzc; tools/oma.sh submit p-bzc > /dev/null 2>&1
echo "theorem bzb : True := by trivial" > proofs/p-bzb.lean; tools/oma.sh submit p-bzb > /dev/null 2>&1; NEW=$(git hash-object proofs/p-bzb.lean)
wait "$SENDER"; RC=$?
check "busy: what a send puts back does not replace what was queued meanwhile" \
  '[ $RC -eq 0 ] && grep -q "p-bzc.lean" .oma/batch/queue.tsv && [ "$(grep -c "p-bzb.lean" .oma/batch/queue.tsv)" = 1 ] && grep "p-bzb.lean" .oma/batch/queue.tsv | grep -q "$NEW"'
tools/oma.sh send > /dev/null 2>&1
busy_file bv; now=$(date +%s); OUT="$(BUSY_OP=fetch BUSY_N=1 OMA_GIT_TIMEOUT=900 PR_NUMBER=178 tools/oma.sh send 2>&1)"; UNTIL=$(awk 'NR == 1 { print $2 }' "$BUSY_LOG")
check "busy: a longer OMA_GIT_TIMEOUT gives the whole send longer too" '(( UNTIL - now >= 1900 && UNTIL - now < 2000 ))'
busy_file bd
OUT="$(BUSY_OP=push BUSY_N=99 BUSY_SAYS="The requested URL returned error: 502" tools/oma.sh send 2>&1)"; RC=$?
check "busy: a push answered 502 that did not arrive is not repeated, and is an error" '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"502"* ]] && busy_kept bd'
: > "$BUSY_LOG"
OUT="$(BUSY_OP=push BUSY_N=99 BUSY_HOW=hang OMA_GIT_TIMEOUT=1 tools/oma.sh send 2>&1)"; RC=$?
check "busy: a push that hangs is stopped, not repeated, and the batch is kept" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"it reads your branch first"* ]] && busy_kept bd && no_git_left'
: > "$BUSY_LOG"
OUT="$(BUSY_OP=push BUSY_N=1 PR_NUMBER=164 tools/oma.sh send 2>&1)"; RC=$?
check "busy: a push refused with 429 is repeated, and the kept batch goes" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/164"* ]] && [ "$(calls)" = 2 ]'
n=164
for how in landed landed502; do
  n=$(( n + 1 )); busy_file "b$how"
  OUT="$(BUSY_OP=push BUSY_N=99 BUSY_HOW=$how OMA_GIT_TIMEOUT=2 PR_NUMBER=$n tools/oma.sh send 2>&1)"; RC=$?
  check "busy: a push that arrived is not reported as failed ($how)" \
    '[ $RC -eq 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"GitHub took the push"* && "$OUT" == *"/pull/$n"* ]] && no_git_left'
done
busy_file be; aged
OUT="$(BUSY_OP=fetch BUSY_N=1 BUSY_SAYS="The requested URL returned error: 403
remote: You have exceeded a secondary rate limit" PR_NUMBER=167 tools/oma.sh send 2>&1)"; RC=$?
check "busy: a 403 of a secondary limit is tried again" '[ $RC -eq 0 ] && [ "$(calls)" = 2 ] && [[ "$OUT" == *"busy (HTTP 403)"* && "$OUT" == *"/pull/167"* ]]'
busy_file bf; aged
OUT="$(BUSY_OP=fetch BUSY_N=1 BUSY_SAYS="$(yes 'The requested URL returned error: 429' | head -n 3000)" PR_NUMBER=168 tools/oma.sh send 2>&1)"; RC=$?
check "busy: a long error does not lose the retry" '[ $RC -eq 0 ] && [ "$(calls)" = 2 ] && [[ "$OUT" == *"/pull/168"* ]]'
busy_file bg
aged 0
OUT="$(BUSY_OP=fetch BUSY_N=99 OMA_GIT_TRIES=02 OMA_GIT_WAIT=00 OMA_MAIN_MAX_AGE=009000 PR_NUMBER=169 tools/oma.sh send 2>&1)"; RC=$?
check "busy: numbers with leading zeros are read as they look" \
  '[ $RC -eq 0 ] && [ "$(calls)" = 2 ] && [[ "$OUT" == *"/pull/169"* && "$OUT" != *"value too great"* ]]'

# git_net alone, with its own waits (OMA_GIT_WAIT unset): after a 429 it waits a minute or more, so within a shorter
# OMA_GIT_MAX_WAIT it asks once; a 5xx is asked again sooner, as before
net() { : > "$BUSY_LOG"; env -u OMA_GIT_WAIT -u GIT_NET_UNTIL "$@" bash -c 'eval "$(sed -n "/^git_net() {/,/^}/p" tools/oma.sh)"
  git_net fetch -q --no-tags https://github.com/lefttosolve2/open-math-agents.git +refs/heads/main:refs/oma/upstream/net' 2>&1; }
OUT="$(net BUSY_OP=fetch BUSY_N=99 OMA_GIT_MAX_WAIT=59)"; RC=$?
check "busy: a limited read is not asked again within a minute" '[ $RC -eq 75 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"after 1 try (HTTP 429"* ]]'
OUT="$(timeout 5 bash -c "$(declare -f net); BUSY_LOG='$BUSY_LOG' net BUSY_OP=fetch BUSY_N=99")"
check "busy: it is asked again after 60 to 90 s" '[ "$(calls)" = 1 ] && [[ "$OUT" =~ Trying\ again\ in\ ([0-9]+)\ s ]] && (( BASH_REMATCH[1] >= 60 && BASH_REMATCH[1] <= 90 ))'
OUT="$(net BUSY_OP=fetch BUSY_N=1 BUSY_SAYS="The requested URL returned error: 502")"; RC=$?
check "busy: a fault of GitHub's is asked again in seconds" '[ $RC -eq 0 ] && [ "$(calls)" = 2 ] && [[ "$OUT" =~ Trying\ again\ in\ ([0-9]+)\ s ]] && (( BASH_REMATCH[1] <= 10 ))'
git update-ref -d refs/oma/upstream/net

# the real git against an upstream that answers with GitHub's headers
python3 -I "$T/answers.py" "$T/answer" "$BUSY_LOG" > "$T/answers.port" & ANSWERS=$!
for i in $(seq 50); do [ -s "$T/answers.port" ] && break; sleep 0.1; done
BUSY_URL="http://127.0.0.1:$(cat "$T/answers.port")/"
busy_http() { printf '%s\n' "$@" > "$T/answer"; : > "$BUSY_LOG"; }
export no_proxy=127.0.0.1 NO_PROXY=127.0.0.1
git config --unset-all url."$T/upstream.git".insteadOf
git config url."$BUSY_URL".insteadOf https://github.com/lefttosolve2/open-math-agents.git
busy_file bh; KEPT="$(cat $STAMP)"; rm -f $STAMP
busy_http 429 "Retry-After: 120"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "busy: Retry-After 120 is over the cap: one request, and it says when to come back" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"asks to wait 2 minutes"*"run the same command again after "[0-2][0-9]:[0-5][0-9]* ]] && busy_kept bh'
busy_http 403 "X-RateLimit-Remaining: 0" "X-RateLimit-Reset: $(( $(date +%s) + 400 ))"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "busy: a 403 with x-ratelimit-reset is a limit, and its time is used" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"asks to wait 7 minutes"*"(HTTP 403)"* ]] && busy_kept bh'
busy_http 429 "Retry-After: 2"; BEGAN=$(date +%s)
OUT="$(OMA_GIT_TRIES=2 tools/oma.sh send 2>&1)"; RC=$?
check "busy: a short Retry-After is waited for" '[ $RC -ne 0 ] && [ "$(calls)" = 2 ] && (( $(date +%s) - BEGAN >= 2 )) && [[ "$OUT" == *"Trying again in 2 s"* ]]'
echo "$KEPT" > $STAMP
busy_http 403
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "busy: a 403 without a limit is an error, the kept main is not used" '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"returned error: 403"* && "$OUT" != *"using upstream main"* ]]'
busy_http hang
OUT="$(OMA_GIT_TRIES=1 OMA_GIT_TIMEOUT=2 tools/oma.sh send 2>&1)"; RC=$?
check "busy: the real git, stopped, leaves no helper running and no lock file" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"o answer from GitHub"* ]] && [[ "$(ps -A -o args=)" != *"$BUSY_URL"* ]] && no_git_left && busy_kept bh'
busy_http hang
OUT="$(OMA_GIT_TRIES=1 GIT_HTTP_LOW_SPEED_TIME=1 tools/oma.sh send 2>&1)"; RC=$?
check "busy: a connection that carries nothing is given up by git itself" '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"o answer from GitHub"* ]] && busy_kept bh'
busy_http 429 "Retry-After: 120"
OUT="$(PR_NUMBER=170 tools/oma.sh send 2>&1)"; RC=$?
check "busy: with a kept main, the send goes on at once" '[ $RC -eq 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"using upstream main as fetched"* && "$OUT" == *"/pull/170"* ]]'
kill "$ANSWERS" 2>/dev/null; wait "$ANSWERS" 2>/dev/null
git config --unset-all url."$BUSY_URL".insteadOf
git config url."$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
rm -f "$T/bin/git"; hash -r; unset OMA_GIT_WAIT GIT_TERMINAL_PROMPT
rm -f proofs/p-b*.lean

# ---- a light clone (join.txt, START): history without old trees; upstream moves with a merge of an older branch -----
# (the clone lacks the trees of older commits: git pull and send must still work, fetching what they need)
git -C "$T/seed" checkout -q main && git -C "$T/seed" pull -q --ff-only "$T/upstream.git" main
git -C "$T/upstream.git" config uploadpack.allowFilter true
git -C "$T/upstream.git" config uploadpack.allowAnySHA1InWant true
git clone -q --depth 1 --filter=blob:none --no-checkout "file://$T/upstream.git" "$T/light" && cd "$T/light" || exit 1
git sparse-checkout set --no-cone '/*' '!/proofs/*' '!/statements/*' '!/reductions/*' && git checkout -q main
git init -q --bare -b main "$T/stale.git"
git -C "$T/stale.git" config uploadpack.allowFilter true
git -C "$T/stale.git" config uploadpack.allowAnySHA1InWant true
git remote set-url origin "file://$T/stale.git"
git remote set-branches origin '*'
git config push.negotiate false
git config url."file://$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
python3 -B tools/light_files.py --setup || exit 1
git fetch -q --unshallow --filter=tree:0 https://github.com/lefttosolve2/open-math-agents.git main
git config user.name t; git config user.email t@t
git -C "$T/seed" checkout -q -b old-side HEAD~1
echo 'theorem side : True := trivial' > "$T/seed/proofs/side.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm side && git -C "$T/seed" checkout -q main
git -C "$T/seed" merge -q --no-ff -m merge old-side || exit 1
# A failed gh repo sync leaves a divergent fork. Only negotiation can find the shared merge on the first push.
stale=$(git -C "$T/seed" commit-tree 'HEAD^{tree}' -p HEAD -m fork) &&
  git -C "$T/seed" push -q "$T/stale.git" "$stale:refs/heads/main" &&
  git -C "$T/seed" commit --allow-empty -qm newer && git -C "$T/seed" push -q origin HEAD:main || exit 1
check "light clone: upstream is marked for on-demand downloads" \
  '[ "$(git config remote.https://github.com/lefttosolve2/open-math-agents.git.promisor)" = true ] && [ "$(git config remote.https://github.com/lefttosolve2/open-math-agents.partialclonefilter)" = blob:none ]'
OUT="$(git pull --ff-only https://github.com/lefttosolve2/open-math-agents.git main 2>&1)"; RC=$?
check "light clone: update from upstream across a merge" \
  '[ $RC -eq 0 ] && [ "$(git rev-parse HEAD)" = "$(git --git-dir="$T/upstream.git" rev-parse main)" ] && [ ! -e proofs ]'
mkdir -p .oma/leases proofs; echo 'theorem light : True := trivial' > proofs/p-light.lean; lease p-light
python3 -B tools/light_files.py p-light
: > "$GH_LOG"
OUT="$(tools/oma.sh submit p-light 2>&1)"; RC=$?
check "light clone: submit queues the file" '[ $RC -eq 0 ] && grep -q proofs/p-light.lean .oma/batch/queue.tsv'
missing() { git rev-list --objects --missing=print HEAD | grep '^?' | sort; }
before=$(missing) || exit 1
blob=$(git -C "$T/seed" rev-parse HEAD:statements/already-stated.lean)
tree=$(git -C "$T/seed" log --max-parents=0 --format=%T HEAD)
check "light clone: a skipped file and an old tree are missing before send" \
  'grep -Fxq "?$blob" <<< "$before" && grep -Fxq "?$tree" <<< "$before"'
OUT="$(PR_NUMBER=200 tools/oma.sh send 2>&1)"; RC=$?
BR="$(git --git-dir="$T/stale.git" for-each-ref --format='%(refname)' 'refs/heads/oma/batch-*')"
check "light clone: send pushes a batch with exactly that file to an unsynced fork" \
  '[ $RC -eq 0 ] && [ "$(git --git-dir="$T/stale.git" log -1 --format= --name-only "$BR")" = proofs/p-light.lean ]'
check "light clone: first send leaves the same objects missing" '[ "$(missing)" = "$before" ]'
[ $FAILS -eq 0 ] || echo "$OUT"

# One refused light download must not fan out to all three promisor remotes.
# Use a fresh clone for the retry checks.
git clone -q --depth 1 --filter=blob:none --no-checkout "file://$T/upstream.git" "$T/refused" && cd "$T/refused" || exit 1
git sparse-checkout set --no-cone '/tools/' '!/proofs/*' '!/statements/*' '!/reductions/*' && git checkout -q main
python3 -B tools/light_files.py --setup || exit 1
start_oma_server "$T/answers.py" "$T/answer" "$BUSY_LOG"
BUSY_URL="http://127.0.0.1:$PORT/"
git config url."$BUSY_URL".insteadOf https://github.com/lefttosolve2/open-math-agents
git remote set-url origin "$BUSY_URL"
busy_http 429 "Retry-After: 120"
OUT="$(tools/oma.sh explore side 2>&1)"; RC=$?
check "light clone: long Retry-After stops after one request, even with multiple remotes" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"asks to wait 2 minutes"* ]] && [ ! -e proofs/side.lean ]'
busy_http 429 "Retry-After: 0"
OUT="$(OMA_GIT_TRIES=9 OMA_GIT_WAIT=0 tools/oma.sh explore side 2>&1)"; RC=$?
check "light clone: a repeated refusal stops at three requests even with a higher shared retry setting" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 3 ]'
busy_http 429 "Retry-After: 1"; BEGAN=$(date +%s)
OUT="$(OMA_GIT_WAIT=0 OMA_GIT_TRIES=2 tools/oma.sh explore side 2>&1)"; RC=$?
check "light clone: short Retry-After is honored, with a bounded number of tries" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 2 ] && (( $(date +%s) - BEGAN >= 1 )) && [[ "$OUT" == *"Trying again in 1 s"* ]]'
busy_http hang
OUT="$(OMA_GIT_TIMEOUT=2 tools/oma.sh explore side 2>&1)"; RC=$?
check "light clone: a stuck download is stopped once without leaving a helper" \
  '[ $RC -ne 0 ] && [ "$(calls)" = 1 ] && [[ "$OUT" == *"o answer from GitHub"* && "$(ps -A -o args=)" != *"$BUSY_URL"* ]]'
git config url."file://$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
python3 -B tools/light_files.py side
git config --unset-all url."file://$T/upstream.git".insteadOf
busy_http 429 "Retry-After: 120"
check "light clone: retry succeeds and repeating a problem does not fetch again" \
  'python3 -B tools/light_files.py side && grep -q "theorem side" proofs/side.lean && [ "$(calls)" = 0 ]'
stop_oma_server "$SERVER_PID"; SERVER_PID=

echo
if [ "$FAILS" -eq 0 ]; then echo "oma batch: all checks passed"; else echo "oma batch: $FAILS FAILED"; exit 1; fi
