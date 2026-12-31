#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    printf '%s\n' 'Usage: sh replay.sh TOPIC_MATHLIB_ENV' >&2
    exit 2
fi

source_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
topic_dir=$(CDPATH= cd -- "$source_dir/../../.." && pwd -P)
lean_env=$(CDPATH= cd -- "$1" && pwd -P)
target="$topic_dir/lean/targets/proposition/Target.lean"
expected=2d891580bd42a53f5efee5c5e584a965a0680fb5908a66a85df99bd1ff4ade00
actual=$(LC_ALL=C shasum -a 256 "$target" | awk '{print $1}')
test "$actual" = "$expected"
for lock in lakefile.toml lake-manifest.json lean-toolchain; do
    cmp "$topic_dir/lean/environment/$lock" "$lean_env/$lock"
done

work_dir=$(mktemp -d "${TMPDIR:-/tmp}/pascal-pair-sums.XXXXXXXX")
trap 'for file in "$work_dir"/*; do if [ -f "$file" ]; then unlink "$file"; fi; done; rmdir "$work_dir"' EXIT
cp "$target" "$source_dir/PascalListedRows.lean" "$source_dir/PascalOffsetBound.lean" \
    "$source_dir/PascalWeightedDrop.lean" "$source_dir/PascalGapBound.lean" \
    "$source_dir/PascalGeometricWindow.lean" "$source_dir/PascalCollisionAsymptotic.lean" \
    "$source_dir/PascalCollisionStrip.lean" "$source_dir/PascalCollisionQuantitative.lean" \
    "$source_dir/PascalCollisionFiniteness.lean" "$source_dir/PascalBalancedFiniteness.lean" \
    "$source_dir/PascalSpanThreeDescent.lean" "$source_dir/PascalSpanThreeRows.lean" \
    "$source_dir/PascalAllSpanThree.lean" \
    "$source_dir/PascalSpanFourForms.lean" "$source_dir/PascalSpanFourCutoffs.lean" \
    "$source_dir/PascalSpanFourStrips.lean" "$source_dir/PascalSpanFourLarge.lean" \
    "$source_dir/PascalSpanFourBridge.lean" "$source_dir/PascalSpanFourClassification.lean" \
    "$source_dir/PascalSpanFourFinite.lean" \
    "$source_dir/PascalClearedResidual.lean" "$source_dir/PascalSpanFiveShort.lean" \
    "$source_dir/PascalSpanFiveSmall.lean" "$source_dir/PascalSpanFiveOther.lean" \
    "$source_dir/PascalSpanFiveOtherTail.lean" "$source_dir/PascalSpanFiveSourceMap.lean" \
    "$source_dir/PascalSpanFiveMergedCutoff.lean" "$source_dir/PascalSpanFiveMergedTail.lean" \
    "$source_dir/PascalSpanFiveUpperTail.lean" "$source_dir/PascalSpanFiveRepeatedMap.lean" \
    "$source_dir/PascalSpanFiveRepeatedTail.lean" "$source_dir/PascalSpanFiveLarge.lean" \
    "$source_dir/PascalSpanFiveComplete.lean" \
    "$source_dir/PascalSpanSixMaps.lean" "$source_dir/PascalSpanSixShort.lean" \
    "$source_dir/PascalSpanSixSmall.lean" "$source_dir/PascalSpanSixTail.lean" \
    "$source_dir/PascalSpanSixComplete.lean" \
    "$source_dir/PascalSpanSevenShort.lean" "$source_dir/PascalSpanSevenSmall.lean" \
    "$source_dir/PascalSpanSevenBounded.lean" "$work_dir/"
cd "$lean_env"
lake env sh -ec '
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    lean --version
    for module in Target PascalListedRows PascalOffsetBound PascalWeightedDrop \
        PascalGapBound PascalGeometricWindow PascalCollisionAsymptotic \
        PascalCollisionStrip PascalCollisionQuantitative PascalCollisionFiniteness \
        PascalBalancedFiniteness PascalSpanThreeDescent PascalSpanThreeRows PascalAllSpanThree \
        PascalSpanFourForms PascalSpanFourCutoffs PascalSpanFourStrips PascalSpanFourLarge \
        PascalSpanFourBridge PascalSpanFourClassification PascalSpanFourFinite \
        PascalClearedResidual PascalSpanFiveShort PascalSpanFiveSmall PascalSpanFiveOther \
        PascalSpanFiveOtherTail PascalSpanFiveSourceMap PascalSpanFiveMergedCutoff \
        PascalSpanFiveMergedTail PascalSpanFiveUpperTail PascalSpanFiveRepeatedMap \
        PascalSpanFiveRepeatedTail PascalSpanFiveLarge PascalSpanFiveComplete \
        PascalSpanSixMaps PascalSpanSixShort PascalSpanSixSmall PascalSpanSixTail PascalSpanSixComplete \
        PascalSpanSevenShort PascalSpanSevenSmall PascalSpanSevenBounded; do
        lean --root="$1" --trust=0 -DwarningAsError=true \
            -o "$1/$module.olean" "$1/$module.lean"
        leanchecker -v "$module"
    done
' sh "$work_dir"
