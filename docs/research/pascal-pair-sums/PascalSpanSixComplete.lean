/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalSpanSixTail
import PascalSpanSixShort
import PascalSpanSixSmall

namespace PascalSpanSixComplete

open PascalSpanSixMaps PascalSpanSixTail

private theorem left25 (i t : ℕ) :
    PascalClearedResidual.residual 6 (i : ℤ) (t : ℤ) 2 5 ≠ 0 := by
  by_cases ht : t ≤ 1000
  · exact PascalSpanSixSmall.small25 ht
  · intro hz
    have h := map614 (i : ℤ) (t : ℤ)
    rw [hz,mul_zero] at h
    have hzero := h
    exact noLarge614 (by positivity : (0 : ℤ) ≤ i)
      (by exact_mod_cast (show 1000 ≤ t by omega)) hzero

private theorem left34 (i t : ℕ) :
    PascalClearedResidual.residual 6 (i : ℤ) (t : ℤ) 3 4 ≠ 0 := by
  by_cases ht : t ≤ 1000
  · exact PascalSpanSixSmall.small34 ht
  · intro hz
    have h := map623 (i : ℤ) (t : ℤ)
    rw [hz,mul_zero] at h
    have hzero := h
    exact noLarge623 (by positivity : (0 : ℤ) ≤ i)
      (by exact_mod_cast (show 1000 ≤ t by omega)) hzero

private theorem left35 (i t : ℕ) :
    PascalClearedResidual.residual 6 (i : ℤ) (t : ℤ) 3 5 ≠ 0 := by
  by_cases ht : t ≤ 1000
  · exact PascalSpanSixSmall.small35 ht
  · intro hz
    have h := map613 (i : ℤ) (t : ℤ)
    rw [hz,mul_zero] at h
    have hzero := h
    exact noLarge613 (by positivity : (0 : ℤ) ≤ i)
      (by exact_mod_cast (show 1000 ≤ t by omega)) hzero

private theorem left44 (i t : ℕ) :
    PascalClearedResidual.residual 6 (i : ℤ) (t : ℤ) 4 4 ≠ 0 := by
  by_cases ht : t ≤ 1000
  · exact PascalSpanSixSmall.small44 ht
  · intro hz
    have h := map622 (i : ℤ) (t : ℤ)
    rw [hz,mul_zero] at h
    have hzero := (mul_eq_zero.mp h).resolve_left (by positivity)
    exact noLarge622 (by positivity : (0 : ℤ) ≤ i)
      (by exact_mod_cast (show 1000 ≤ t by omega)) hzero

private theorem left45 (i t : ℕ) :
    PascalClearedResidual.residual 6 (i : ℤ) (t : ℤ) 4 5 ≠ 0 := by
  by_cases ht : t ≤ 1000
  · exact PascalSpanSixSmall.small45 ht
  · intro hz
    have h := map612 (i : ℤ) (t : ℤ)
    rw [hz,mul_zero] at h
    have hzero := h
    exact noLarge612 (by positivity : (0 : ℤ) ≤ i)
      (by exact_mod_cast (show 1000 ≤ t by omega)) hzero

private theorem left55 (i t : ℕ) :
    PascalClearedResidual.residual 6 (i : ℤ) (t : ℤ) 5 5 ≠ 0 := by
  by_cases ht : t ≤ 1000
  · exact PascalSpanSixSmall.small55 ht
  · intro hz
    have h := map611 (i : ℤ) (t : ℤ)
    rw [hz,mul_zero] at h
    have hzero := h
    exact noLarge611 (by positivity : (0 : ℤ) ≤ i)
      (by exact_mod_cast (show 1000 ≤ t by omega)) hzero

theorem complete {n i a b : ℕ} (hi : i+6 ≤ n/2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < 6) :
    n.choose i+n.choose (i+6) ≠ n.choose (i+a)+n.choose (i+b) := by
  obtain ⟨t,row⟩ : ∃ t : ℕ, n=2*i+t+2*6 := ⟨n-2*i-12,by omega⟩
  intro hc
  have hz := (PascalClearedResidual.collision_iff row (by omega : a ≤ 6)
    (by omega : b ≤ 6)).mp hc
  by_cases hs : a+b ≤ 6
  · exact PascalSpanSixShort.no_root i t ha hab hb hs hz
  · have ha6 : a < 6 := by omega
    interval_cases a <;> interval_cases b <;> try omega
    · exact left25 i t hz
    · exact left34 i t hz
    · exact left35 i t hz
    · exact left44 i t hz
    · exact left45 i t hz
    · exact left55 i t hz

end PascalSpanSixComplete

#print axioms PascalSpanSixComplete.complete
