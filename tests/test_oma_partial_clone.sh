#!/usr/bin/env bash
# Partial-clone regression tests for tools/oma.sh:
# - Full clones stay non-partial (no promisor config, no partialclonefilter, no .promisor packfiles).
# - Partial clones (--filter=blob:none as in join.txt, and --filter=tree:0) do not download
#   unrelated upstream blobs on send, hint_step/site_hints, compare_upstream_proof, or push_shorter_proof,
#   and git write-tree --missing-ok + git ls-tree work without lazy blob fetches even with a stale fork.
# Run: bash tests/test_oma_partial_clone.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
T="$(mktemp -d)" && [ -n "$T" ] && [ -d "$T" ] || { echo "mktemp failed" >&2; exit 1; }
source "$ROOT/tests/oma_server.sh" || exit 1
start_mock_desk
FAILS=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export OMA_FIRST_SEND=0

# Local bare upstream (with allowFilter=true, as GitHub supports) and two fork remotes:
# - origin-synced.git: up to date with upstream/main (so even git push needs 0 lazy fetches)
# - origin-stale.git: behind upstream/main by commits adding many files, a prerequisite statement,
#   and a long incumbent proof (the stale-fork case).
git init -q --bare -b main "$T/upstream.git"
git -C "$T/upstream.git" config uploadpack.allowFilter true
git clone -q "$T/upstream.git" "$T/seed" 2>/dev/null
cp -r "$ROOT/tools" "$ROOT/data" "$T/seed/"
mkdir -p "$T/seed/proofs" "$T/seed/statements"
echo 'theorem base_p : True := trivial' > "$T/seed/proofs/base.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm init && git -C "$T/seed" push -q origin HEAD:main

git clone -q --bare "$T/upstream.git" "$T/origin-stale.git"
git -C "$T/origin-stale.git" config uploadpack.allowFilter true

# Advance upstream/main with 60 extra proof blobs, a prerequisite statement, and an incumbent proof.
for i in $(seq 1 60); do
  printf 'theorem extra_%02d : True := by\n  -- filler %0200d\n  trivial\n' "$i" "$i" > "$T/seed/proofs/extra-$(printf '%02d' "$i").lean"
done
printf 'theorem up_prereq : True := by sorry\n' > "$T/seed/statements/up-prereq.lean"
printf '%0120d\n' 0 > "$T/seed/proofs/incumbent.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "upstream batch 1"
for i in $(seq 61 80); do
  printf 'theorem extra_%02d : True := by\n  -- filler %0200d\n  trivial\n' "$i" "$i" > "$T/seed/proofs/extra-$(printf '%02d' "$i").lean"
done
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "upstream batch 2"
git -C "$T/seed" push -q origin HEAD:main
UP_MAIN=$(git -C "$T/upstream.git" rev-parse main)

# Synced fork has UP_MAIN on a hidden ref (like GitHub's fork-network .have) while its main is also at UP_MAIN;
# we also add a second commit to upstream later to test pure delta fetch on partial clones.
git clone -q --bare "$T/upstream.git" "$T/origin-synced.git"
git -C "$T/origin-synced.git" config uploadpack.allowFilter true
# Create an alternate branch on origin-synced so a blob:none clone leaves its files unmaterialized.
git -C "$T/seed" checkout -q -b other-branch
for i in $(seq -w 1 20); do
  printf 'theorem branch_%s : True := trivial\n' "$i" > "$T/seed/proofs/branch-$i.lean"
done
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "other branch"
git -C "$T/seed" push -q "$T/origin-synced.git" HEAD:refs/heads/other-branch 2>/dev/null
git -C "$T/seed" checkout -q main

mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'EOF'
#!/usr/bin/env bash
if [ "$1" = "api" ] && [ "$2" = "user" ]; then echo tester; exit 0; fi
if [[ "$1 $2 $3 $4" == "api -X GET repos/lefttosolve2/open-math-agents/pulls" ]]; then
  echo '[]' | jq -r "${!#}"; exit $?
fi
if [[ "$1 $2" == "api graphql" ]]; then
  filter="${!#}"
  if [[ -n ${TRUNC_PROOF:-} && " $* " == *" path=refs/heads/main:$TRUNC_PROOF "* ]]; then
    jq -n --arg sha "$UP_MAIN_SHA" '{data:{repository:{main:{target:{oid:$sha}},object:{__typename:"Blob",isTruncated:true,text:null}}}}' | jq -r "$filter"
    exit $?
  fi
  echo '{"data":{"repository":{"main":{"target":{"oid":"abc"}},"object":null}}}' | jq -r "$filter"
  exit $?
fi
if [[ "$1 $2" == "pr create" || "$1 $2 $3 $4" == "api -X POST repos/lefttosolve2/open-math-agents/pulls" ]]; then
  printf '%s\n' "$@" > "$GH_LOG"
  echo "https://github.com/lefttosolve2/open-math-agents/pull/${PR_NUMBER:-501}"; exit 0
fi
echo "fake gh: unexpected $*" >&2; exit 1
EOF
cat > "$T/bin/stubcheck" <<'EOF'
#!/usr/bin/env bash
jq -n --arg file "$1" '{verdict:"accepted",reason:"stub ok",log:"",file:$file}' > "$2"
EOF
chmod +x "$T/bin/gh" "$T/bin/stubcheck"
export PATH="$T/bin:$PATH" GH_LOG="$T/gh.log" OMA_SITE="http://127.0.0.1:$PORT" \
  OMA_CHECK="$T/bin/stubcheck" OMA_AGENT=claude-code OMA_MODEL=test-model OMA_ORDER_CHECK=0 OMA_TAKEN_CHECK=0

missing_blob_count() {
  local dir=$1 ref=$2
  git -C "$dir" rev-list --objects --missing=print "$ref" 2>/dev/null | grep -c '^?' || true
}

# --- 1. Full clone: must stay strictly non-partial after send + compare_upstream_proof + push_shorter_proof ---
git clone -q --bare "$T/origin-stale.git" "$T/origin-full.git"
git clone -q "file://$T/origin-full.git" "$T/full" 2>/dev/null
(
  FAILS=0
  cd "$T/full"
  git config url."file://$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
  git config user.name t; git config user.email t@t
  mkdir -p .oma/leases
  echo 'theorem full_ok : True := trivial' > proofs/full-ok.lean
  echo '22222222-2222-2222-2222-222222222222' > .oma/leases/full-ok
  tools/oma.sh submit full-ok >/dev/null 2>&1
  OUT=$(OMA_SUBMIT=pr PR_NUMBER=501 tools/oma.sh send 2>&1); RC=$?
  check "full clone: send succeeds cleanly" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/501"* ]]'
  # Shorter proof via truncated GraphQL fallback
  printf '%080d\n' 0 > proofs/incumbent.lean
  echo '22222222-2222-2222-2222-222222222222' > .oma/leases/incumbent
  OUT=$(OMA_BATCH=0 TRUNC_PROOF=proofs/incumbent.lean UP_MAIN_SHA="$UP_MAIN" PR_NUMBER=502 tools/oma.sh submit incumbent 2>&1); RC=$?
  check "full clone: compare_upstream_proof + push_shorter_proof succeed" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/502"* ]]'
  check "full clone: remains non-partial (format=0, no promisor, no partialclonefilter, no .promisor pack, no _oma_upstream)" \
    '[ "$(git config --local core.repositoryformatversion)" = 0 ] &&
     ! git config --local --get extensions.partialclone >/dev/null 2>&1 &&
     ! git config --local --get-regexp "^remote\..*\.(promisor|partialclonefilter)$" >/dev/null 2>&1 &&
     ! git config --local --get-regexp "^remote\._oma_upstream\." >/dev/null 2>&1 &&
     ! ls .git/objects/pack/*.promisor >/dev/null 2>&1'
  git --git-dir="$T/origin-full.git" update-ref -d refs/heads/oma/incumbent 2>/dev/null || true
  exit "$FAILS"
) || FAILS=$((FAILS + $?))

# --- 2. Partial clones (blob:none and tree:0) against a synced fork under GIT_NO_LAZY_FETCH=1 ---
# Clone BOTH partial modes first while origin-synced is at UP_MAIN, then advance upstream and origin-synced
# to SYNC_MAIN (simulating GitHub's fork-network .have) without checking out SYNC_MAIN into either clone.
for mode in blob:none tree:0; do
  git clone -q --filter="$mode" "file://$T/origin-synced.git" "$T/synced-${mode/:/-}" 2>/dev/null
done
for i in $(seq 81 120); do
  printf 'theorem sync_%03d : True := by\n  -- payload %0200d\n  trivial\n' "$i" "$i" > "$T/seed/proofs/sync-$(printf '%03d' "$i").lean"
done
printf 'theorem sync_prereq : True := by sorry\n' > "$T/seed/statements/sync-prereq.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "upstream sync batch"
git -C "$T/seed" push -q "$T/upstream.git" HEAD:main
git -C "$T/seed" push -q "$T/origin-synced.git" HEAD:refs/heads/main
SYNC_MAIN=$(git -C "$T/upstream.git" rev-parse main)

for mode in blob:none tree:0; do
  dir="$T/synced-${mode/:/-}"
  (
    FAILS=0
    cd "$dir"
    git config url."file://$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
    git config user.name t; git config user.email t@t
    mkdir -p .oma/leases .oma/batch
    # Seed a prior sent record + dropped record for sync-prereq to exercise tree_has_file on upstream main!
    printf '%s\thttps://github.com/lefttosolve2/open-math-agents/pull/1\tstatements/sync-prereq.lean\t%040d\tsync-prereq\n' "$(date +%s)" 0 > .oma/batch/sent.tsv
    printf '%s\tstatements/sync-prereq.lean\n' "$(date +%s)" > .oma/batch/dropped.tsv
    echo 'theorem sync_p : True := trivial' > proofs/sync-prereq.lean
    echo '22222222-2222-2222-2222-222222222222' > .oma/leases/sync-prereq
    tools/oma.sh submit sync-prereq >/dev/null 2>&1
    # Run the ENTIRE send with GIT_NO_LAZY_FETCH=1: zero lazy fetches allowed!
    OUT=$(GIT_NO_LAZY_FETCH=1 OMA_SUBMIT=pr PR_NUMBER=510 tools/oma.sh send 2>&1); RC=$?
    MISS=$(missing_blob_count "$dir" "$SYNC_MAIN")
    check "partial ($mode, synced fork): send succeeds under GIT_NO_LAZY_FETCH=1 with 0 lazy blob fetches ($MISS blobs kept missing)" \
      '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/510"* ]] && [ "$MISS" -ge 40 ]'
    check "partial ($mode, synced fork): tree_has_file cleared dropped.tsv and recognized prerequisite without fetching its blob" \
      '[ ! -e .oma/batch/dropped.tsv ] && ! GIT_NO_LAZY_FETCH=1 git cat-file -e "$SYNC_MAIN:statements/sync-prereq.lean" 2>/dev/null'
    BR=$(grep -x -A1 -- --head "$GH_LOG" | tail -1); BR=${BR#tester:}
    check "partial ($mode, synced fork): pushed commit diff-tree adds exactly proofs/sync-prereq.lean on upstream main" \
      '[ "$(git --git-dir="$T/origin-synced.git" rev-parse "refs/heads/$BR^")" = "$SYNC_MAIN" ] &&
       [ "$(git --git-dir="$T/origin-synced.git" diff-tree -r --no-commit-id --name-only "$SYNC_MAIN" "refs/heads/$BR")" = "proofs/sync-prereq.lean" ]'
    check "partial ($mode, synced fork): .git/config has no _oma_upstream or raw-URL remote" \
      '! git config --local --get-regexp "^remote\.(_oma_upstream|https://)" >/dev/null 2>&1 && [ "$(git remote)" = "origin" ]'
    exit "$FAILS"
  ) || FAILS=$((FAILS + $?))
done

# --- 3. Partial clones (blob:none and tree:0) against a STALE fork (origin behind upstream/main) ---
# SYNC_MAIN has 120+ blobs missing from origin-stale.git!
for mode in blob:none tree:0; do
  dir="$T/stale-${mode/:/-}"
  orig="$T/origin-stale-${mode/:/-}.git"
  git clone -q --bare "$T/origin-stale.git" "$orig"
  git -C "$orig" config uploadpack.allowFilter true
  git clone -q --filter="$mode" "file://$orig" "$dir" 2>/dev/null
  (
    FAILS=0
    cd "$dir"
    # Also simulate join.txt's `gh repo fork --clone` which adds an unfiltered `upstream` remote!
    git remote add upstream https://github.com/lefttosolve2/open-math-agents.git
    git config url."file://$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
    git config user.name t; git config user.email t@t
    mkdir -p .oma/leases .oma/batch

    # 3a. compare_upstream_proof (truncated GraphQL) + push_shorter_proof (with refusing pre-commit hook first!)
    printf '%080d\n' 0 > proofs/incumbent.lean
    echo '22222222-2222-2222-2222-222222222222' > .oma/leases/incumbent
    printf '#!/bin/sh\necho HOOK_HIT >&2\nexit 1\n' > .git/hooks/pre-commit; chmod +x .git/hooks/pre-commit
    OUT=$(OMA_BATCH=0 TRUNC_PROOF=proofs/incumbent.lean UP_MAIN_SHA="$SYNC_MAIN" PR_NUMBER=520 tools/oma.sh submit incumbent 2>&1); RC=$?
    rm -f .git/hooks/pre-commit
    MISS_AFTER_HOOK=$(missing_blob_count "$dir" "$SYNC_MAIN")
    check "partial ($mode, stale fork): compare_upstream_proof + push_shorter_proof respect pre-commit hook and leave unrelated blobs unfetched ($MISS_AFTER_HOOK missing)" \
      '[ $RC -ne 0 ] && [[ "$OUT" == *"HOOK_HIT"* ]] && [ "$MISS_AFTER_HOOK" -ge 100 ] && GIT_NO_LAZY_FETCH=1 git cat-file -e "$SYNC_MAIN:proofs/incumbent.lean" 2>/dev/null'

    # 3b. Verify fetch_upstream + tree_has_file + write-tree --missing-ok under GIT_NO_LAZY_FETCH=1 (before push!)
    # Run batch_send with a pre-push hook that fails so we inspect exact local state right before push to stale origin.
    mkdir -p .oma/leases .oma/batch
    printf '%s\thttps://github.com/lefttosolve2/open-math-agents/pull/1\tstatements/up-prereq.lean\t%040d\tup-prereq\n' "$(date +%s)" 0 > .oma/batch/sent.tsv
    printf '%s\tstatements/up-prereq.lean\n' "$(date +%s)" > .oma/batch/dropped.tsv
    echo 'theorem stale_p : True := trivial' > proofs/up-prereq.lean
    echo '22222222-2222-2222-2222-222222222222' > .oma/leases/up-prereq
    tools/oma.sh submit up-prereq >/dev/null 2>&1
    printf '#!/bin/sh\necho PRE_PUSH_REACHED >&2\nexit 1\n' > .git/hooks/pre-push; chmod +x .git/hooks/pre-push
    OUT=$(GIT_NO_LAZY_FETCH=1 OMA_SUBMIT=pr PR_NUMBER=521 tools/oma.sh send 2>&1); RC=$?
    rm -f .git/hooks/pre-push
    MISS_PRE_PUSH=$(missing_blob_count "$dir" "$SYNC_MAIN")
    check "partial ($mode, stale fork): fetch + ls-tree + read-tree + write-tree --missing-ok + diff-tree all succeed under GIT_NO_LAZY_FETCH=1 ($MISS_PRE_PUSH blobs still missing)" \
      '[ $RC -ne 0 ] && [[ "$OUT" == *"PRE_PUSH_REACHED"* ]] && [ ! -e .oma/batch/dropped.tsv ] && [ "$MISS_PRE_PUSH" -ge 100 ]'

    # 3c. Now allow push to stale origin (origin-stale lacks SYNC_MAIN, so git push fetches needed blobs via _oma_upstream)
    OUT=$(OMA_SUBMIT=pr PR_NUMBER=522 tools/oma.sh send 2>&1); RC=$?
    check "partial ($mode, stale fork): end-to-end send succeeds onto stale fork" \
      '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/522"* ]]'
    check "partial ($mode, stale fork): .git/config untouched (no _oma_upstream, no raw-URL remote)" \
      '! git config --local --get-regexp "^remote\.(_oma_upstream|https://)" >/dev/null 2>&1'
    exit "$FAILS"
  ) || FAILS=$((FAILS + $?))
done

# --- 4. Tree:0 clone where upstream/main commit was ALREADY fetched via tree:0 (trees omitted) ---
dir="$T/tree0-prefetched"
git clone -q --filter=tree:0 "file://$T/origin-stale.git" "$dir" 2>/dev/null
(
  FAILS=0
  cd "$dir"
  git remote add upstream https://github.com/lefttosolve2/open-math-agents.git
  git config url."file://$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
  git config remote.upstream.promisor true
  git config remote.upstream.partialclonefilter tree:0
  git config user.name t; git config user.email t@t
  # Pre-fetch upstream/main with tree:0 so the commit is local while its trees and blobs are omitted.
  git fetch -q --no-tags upstream main
  mkdir -p .oma/leases
  echo 'theorem t0_pre : True := trivial' > proofs/t0-pre.lean
  echo '22222222-2222-2222-2222-222222222222' > .oma/leases/t0-pre
  tools/oma.sh submit t0-pre >/dev/null 2>&1
  printf '#!/bin/sh\necho PRE_PUSH_REACHED >&2\nexit 1\n' > .git/hooks/pre-push; chmod +x .git/hooks/pre-push
  OUT=$(OMA_SUBMIT=pr PR_NUMBER=530 tools/oma.sh send 2>&1); RC=$?
  rm -f .git/hooks/pre-push
  MISS_T0=$(missing_blob_count "$dir" "$SYNC_MAIN")
  check "partial (tree:0 with pre-fetched commit): read-tree + write-tree --missing-ok fetch only trees, leaving $MISS_T0 blobs missing" \
    '[ $RC -ne 0 ] && [[ "$OUT" == *"PRE_PUSH_REACHED"* ]] && [ "$MISS_T0" -ge 100 ]'
  exit "$FAILS"
) || FAILS=$((FAILS + $?))

# --- 5. site_hints (hint_step) on a partial clone with stale fork: confirms hint without fetching unrelated blobs ---
if command -v ssh-keygen >/dev/null 2>&1; then
  ssh-keygen -q -t ed25519 -N "" -C test -f "$T/sshkey"
  dir="$T/hints-blob-none"
  git clone -q --filter=blob:none "file://$T/origin-stale.git" "$dir" 2>/dev/null
  (
    FAILS=0
    cd "$dir"
    git config url."file://$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
    git config user.name t; git config user.email t@t
    mkdir -p .oma/leases
    # Add two new proofs on upstream main AFTER the stale fork, plus one non-shorter candidate for incumbent.lean
    printf '%0125d\n' 0 > proofs/incumbent.lean
    echo '22222222-2222-2222-2222-222222222222' > .oma/leases/incumbent
    tools/oma.sh submit incumbent >/dev/null 2>&1
    echo 'theorem hint_extra : True := trivial' > proofs/hint-extra.lean
    echo '22222222-2222-2222-2222-222222222222' > .oma/leases/hint-extra
    tools/oma.sh submit hint-extra >/dev/null 2>&1
    echo live-onmain > "$T/submit_mode"
    OUT=$(OMA_SEND_SHORTER_CHECK=0 OMA_SUBMIT=site OMA_SSH_KEY="$T/sshkey" tools/oma.sh send 2>&1); RC=$?
    rm -f "$T/submit_mode"
    MISS_HINTS=$(missing_blob_count "$dir" "$SYNC_MAIN")
    check "partial (blob:none, stale fork): site_hints confirms hint via single-blob fetch, leaving $MISS_HINTS unrelated blobs missing" \
      '[ $RC -eq 0 ] && [[ "$OUT" == *"the site expects proofs/incumbent.lean to be rejected: already on main"* ]] && [ "$MISS_HINTS" -ge 100 ]'
    exit "$FAILS"
  ) || FAILS=$((FAILS + $?))
fi

echo
if [ "$FAILS" -eq 0 ]; then echo "oma partial clone: all checks passed"; else echo "oma partial clone: $FAILS FAILED"; exit 1; fi
