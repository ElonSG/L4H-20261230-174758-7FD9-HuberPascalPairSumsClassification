/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalSpanFiveShort
import PascalSpanFiveOtherTail
import PascalSpanFiveUpperTail
import PascalSpanFiveRepeatedTail

namespace PascalSpanFiveLarge

open PascalSpanFiveShort (expand_weights)

theorem large24 {i t : ℤ} (hi : 0 ≤ i) (ht : 1000 < t) :
    PascalClearedResidual.residual 5 i t 2 4 ≠ 0 := by
  intro hz
  apply PascalSpanFiveOther.excludeLarge513 (t := t) hi (by omega)
  rw [PascalSpanFiveOther.map513]
  obtain ⟨h0,_,h2,_,h4,h5⟩ := expand_weights i t
  simp only [PascalClearedResidual.residual,h0,h2,h4,h5] at hz
  unfold PascalSpanFiveOther.w0 PascalSpanFiveOther.w5 PascalSpanFiveOther.w2 PascalSpanFiveOther.w4
  linear_combination 16 * hz

theorem large33 {i t : ℤ} (hi : 0 ≤ i) (ht : 1000 < t) :
    PascalClearedResidual.residual 5 i t 3 3 ≠ 0 := by
  intro hz
  apply PascalSpanFiveOther.excludeLarge522 (t := t) hi (by omega)
  rw [PascalSpanFiveOther.map522]
  obtain ⟨h0,_,_,h3,_,h5⟩ := expand_weights i t
  simp only [PascalClearedResidual.residual,h0,h3,h5] at hz
  unfold PascalSpanFiveOther.w0 PascalSpanFiveOther.w5 PascalSpanFiveOther.w3
  linear_combination 16 * hz

theorem large34 {i t : ℤ} (hi : 0 ≤ i) (ht : 1000 < t) :
    PascalClearedResidual.residual 5 i t 3 4 ≠ 0 := by
  intro hz
  apply PascalSpanFiveSourceMap.large_offset_exclusion hi ht
  obtain ⟨h0,_,_,h3,h4,h5⟩ := expand_weights i t
  simp only [PascalClearedResidual.residual,h0,h3,h4,h5] at hz
  have h := PascalSpanFiveSourceMap.clearing_identity i t
  have zero : (2*i+t+11)*PascalSpanFiveSourceMap.huber t i = 0 := by
    linear_combination hz-h
  exact (mul_eq_zero.mp zero).resolve_left (by omega)

theorem large44 {i t : ℤ} (hi : 0 ≤ i) (ht : 1000 < t) :
    PascalClearedResidual.residual 5 i t 4 4 ≠ 0 := by
  intro hz
  apply PascalSpanFiveRepeatedMap.excludeLargeOffset (t := t) hi (by omega)
  obtain ⟨h0,_,_,_,h4,h5⟩ := expand_weights i t
  simp only [PascalClearedResidual.residual,h0,h4,h5] at hz
  unfold PascalSpanFiveRepeatedMap.cleared
  linear_combination hz

end PascalSpanFiveLarge

#print axioms PascalSpanFiveLarge.large24
#print axioms PascalSpanFiveLarge.large33
#print axioms PascalSpanFiveLarge.large34
#print axioms PascalSpanFiveLarge.large44
