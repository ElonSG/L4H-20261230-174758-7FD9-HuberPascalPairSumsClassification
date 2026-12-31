/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalSpanFiveSmall
import PascalSpanFiveLarge

namespace PascalSpanFiveComplete

private theorem only_residual_root {i t a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < 5)
    (h : PascalClearedResidual.residual 5 (i : ℤ) (t : ℤ) a b = 0) :
    a=3 ∧ b=4 ∧ t=10 ∧ i=16 := by
  have hlong : 5 < a+b := by
    by_contra! hs
    exact PascalSpanFiveShort.short_no_root i t ha hab hb hs h
  have ha5 : a < 5 := by omega
  have hi : (0 : ℤ) ≤ i := by positivity
  interval_cases a <;> interval_cases b <;> try omega
  · by_cases ht : t ≤ 1000
    · exact (PascalSpanFiveSmall.small24 ht h).elim
    · exact (PascalSpanFiveLarge.large24 hi (by exact_mod_cast Nat.lt_of_not_ge ht) h).elim
  · by_cases ht : t ≤ 1000
    · exact (PascalSpanFiveSmall.small33 ht h).elim
    · exact (PascalSpanFiveLarge.large33 hi (by exact_mod_cast Nat.lt_of_not_ge ht) h).elim
  · have ht : t = 10 := by
      by_contra h10
      by_cases hs : t ≤ 1000
      · exact PascalSpanFiveSmall.small34 hs h10 h
      · exact PascalSpanFiveLarge.large34 hi (by exact_mod_cast Nat.lt_of_not_ge hs) h
    subst t
    exact ⟨rfl,rfl,rfl, PascalClearedResidual.unique_root (by decide) (by decide) (by decide) h (by decide)⟩
  · by_cases ht : t ≤ 1000
    · exact (PascalSpanFiveSmall.small44 ht h).elim
    · exact (PascalSpanFiveLarge.large44 hi (by exact_mod_cast Nat.lt_of_not_ge ht) h).elim

theorem complete {n i a b : ℕ} (hi : i+5 ≤ n/2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < 5) :
    n.choose i+n.choose (i+5) = n.choose (i+a)+n.choose (i+b) ↔
      n=52 ∧ i=16 ∧ a=3 ∧ b=4 := by
  obtain ⟨t,row⟩ : ∃ t : ℕ, n=2*i+t+2*5 := ⟨n-2*i-10,by omega⟩
  constructor
  · intro hc
    have hz := (PascalClearedResidual.collision_iff row (by omega : a ≤ 5) (by omega : b ≤ 5)).mp hc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := only_residual_root ha hab hb hz
    exact ⟨by omega,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    decide

end PascalSpanFiveComplete

#print axioms PascalSpanFiveComplete.complete
