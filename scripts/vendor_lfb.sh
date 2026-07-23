#!/usr/bin/env bash
# Vendor the minimal LocalFieldBasics subtree needed for Otriangle's LCFT implementation.
#
# Copies, from the arxiv_formalization git HEAD (committed state only), exactly the transitive
# import closure of the seed modules that provide the local-reciprocity statements.  Nothing
# else is copied: no Blueprint/, no IUTInterface/, no documentation, no orphan modules.
#
# Module paths are rewritten `ArxivFormalization.LocalFieldBasics.*` -> `Otriangle.LFB.*`.
# The namespace `LocalFieldBasics` is kept unchanged (it does not clash with this project),
# so only import lines change.
#
# Usage: scripts/vendor_lfb.sh [ARXIV_REPO_PATH]
set -euo pipefail

ARXIV="${1:-$HOME/Documents/LEAN_Projects.nosync/arxiv_formalization}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
DEST="$ROOT/Otriangle/LFB"
SRC_PREFIX="ArxivFormalization/LocalFieldBasics"
MOD_PREFIX="ArxivFormalization.LocalFieldBasics"

# Seed modules: the production files supplying the local Artin map, its six properties, and
# everything the capstone statements (extracted from Blueprint/Reciprocity.lean) consume.
SEEDS=(
  GaloisAction.LocalArtinMap
  GaloisAction.LocalArtinInjectivity
  GaloisAction.LocalArtinDensity
  GaloisAction.LocalArtinUnitInertiaEquality
  GaloisAction.LocalArtinUnitInertiaAssembly
  GaloisAction.LocalArtinUnitInertia
  GaloisAction.LocalArtinUnitFiniteCoordinates
  GaloisAction.LocalArtinUnitTopology
  GaloisAction.LocalArtinFrobeniusProjection
  GaloisAction.LocalArtinUnramifiedProjection
  GaloisAction.LocalArtinResidueExponent
  GaloisAction.FrobeniusProjection
  GaloisAction.AbelianizedInertiaExactSequence
  GaloisAction.InertiaExactSequence
  GaloisAction.AbsoluteResidue
  GaloisAction.AbsoluteResidueKernel
  GaloisAction.AbsoluteResidueQuotient
  GaloisAction.AbsoluteResidueFrobenius
  GaloisAction.AbsoluteInertiaUnramifiedRestriction
  GaloisAction.AbsoluteAbelian
  GaloisAction.AbsoluteGaloisEquiv
  GaloisAction.GaloisRestriction
  GaloisAction.GaloisTransfer
  GaloisAction.GaloisTransferFiniteCoordinate
  GaloisAction.ArtinTransferFiniteCoordinate
  GaloisAction.FiniteArtinEquivariance
  GaloisAction.FiniteArtinNaturality
  GaloisAction.FiniteArtinContinuity
  GaloisAction.FiniteArtinBaseChange
  GaloisAction.FiniteAbelianBaseChange
  GaloisAction.FiniteNormIntersection
  GaloisAction.NormIntersectionValuation
  Extension.FieldNorm
  GaloisAction.FieldNormOrder
  Auxiliary.TopologicalAbelianization
)

if [ ! -d "$ARXIV/.git" ]; then
  echo "error: arxiv_formalization repo not found at $ARXIV" >&2
  exit 1
fi

rev="$(git -C "$ARXIV" rev-parse HEAD)"
echo "vendoring closure of ${#SEEDS[@]} seeds from $ARXIV @ $rev"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

git -C "$ARXIV" archive HEAD -- "$SRC_PREFIX" | tar -x -C "$tmp"
srcroot="$tmp/$SRC_PREFIX"

# Breadth-first transitive closure over `import ArxivFormalization.LocalFieldBasics.*` lines.
closure_file="$tmp/closure.txt"
queue_file="$tmp/queue.txt"
: > "$closure_file"
printf '%s\n' "${SEEDS[@]}" > "$queue_file"

while [ -s "$queue_file" ]; do
  mod="$(head -n 1 "$queue_file")"
  tail -n +2 "$queue_file" > "$queue_file.tmp" && mv "$queue_file.tmp" "$queue_file"
  grep -qx "$mod" "$closure_file" && continue
  rel="$(printf '%s' "$mod" | tr . /).lean"
  if [ ! -f "$srcroot/$rel" ]; then
    echo "error: module $MOD_PREFIX.$mod not found at $rel" >&2
    exit 1
  fi
  echo "$mod" >> "$closure_file"
  # shellcheck disable=SC2013
  sed -n "s/^import $MOD_PREFIX\.\([A-Za-z0-9_.]*\).*/\1/p" "$srcroot/$rel" >> "$queue_file"
done

sort -o "$closure_file" "$closure_file"
count="$(wc -l < "$closure_file" | tr -d ' ')"
echo "closure: $count modules"

rm -rf "$DEST"
mkdir -p "$DEST"

while IFS= read -r mod; do
  rel="$(printf '%s' "$mod" | tr . /).lean"
  mkdir -p "$DEST/$(dirname "$rel")"
  cp "$srcroot/$rel" "$DEST/$rel"
done < "$closure_file"

# Rewrite module paths.
find "$DEST" -name '*.lean' -print0 | xargs -0 sed -i '' \
  -e "s/$MOD_PREFIX/Otriangle.LFB/g"

# Fail loudly if any ArxivFormalization reference survives.
if grep -rn 'ArxivFormalization' "$DEST" --include='*.lean'; then
  echo "error: unresolved ArxivFormalization references remain" >&2
  exit 1
fi

echo "$rev" > "$DEST/VENDORED_REV"
echo "done: $DEST ($count modules, source rev $rev)"
