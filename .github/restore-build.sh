#!/usr/bin/env bash
# An optional warm start. A failed download or unpack must leave Lake a clean tree.
set -euo pipefail

# A removed or renamed module could leave an importable .olean behind.
if ! git diff --quiet --no-renames --diff-filter=D "$BASE_SHA" HEAD -- '*.lean'; then
  echo 'Cold build (module removed or base unavailable)'
  exit 0
fi

# Use only a successful master push of this workflow at the exact PR base.
run=$(gh api "repos/$GITHUB_REPOSITORY/actions/workflows/lean.yml/runs?event=push&branch=master&status=success&head_sha=$BASE_SHA" \
  --jq '.workflow_runs[0].id // empty')
if [[ -z "$run" ]]; then
  echo 'Cold build (no successful base run)'
  exit 0
fi

stage=$(mktemp -d "$RUNNER_TEMP/lake.XXXXXXXX")
gh run download "$run" --repo "$GITHUB_REPOSITORY" --name "$BUILD_NAME" --dir "$stage"
tar --zstd -xf "$stage/build.tar.zst" -C "$stage"
test ! -e .lake
mv "$stage/.lake" .lake
echo "Restored Lake build from master run $run ($BASE_SHA)"
