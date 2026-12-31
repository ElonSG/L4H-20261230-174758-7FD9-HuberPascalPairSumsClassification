import PascalCollisionAsymptotic

open scoped BigOperators

namespace PascalBalancedFiniteness

/-- Simplifying the fourth coefficient after taking a formal logarithm of
the product and restoring the product by the exponential series. -/
theorem fourth_coefficient_difference (d h A tail : ℚ) :
    let L := d*A-d/2
    let S₂ := d^2-4*h
    let E := fun s₂ L₂ L₄ : ℚ =>
      L₄+(1/3-A)*s₂+L₂^2/2+s₂*L₂/2+s₂^2/24
    E S₂ (L+2*h) (tail+2*h*(1-A)) - E (d^2) L tail =
      2*h*(A-1+(d^2-2*h+4)/3) := by
  dsimp
  ring

theorem shift_exceeds_span {d a : ℚ} (hd : 4 < d) :
    d < (d^2+(d-2*a)^2+8)/6 := by
  have h := mul_pos (show 0 < d-2 by linarith) (sub_pos.mpr hd)
  nlinarith [sq_nonneg (d-2*a)]

theorem zero_offset_ratio {d K : ℝ} {a : ℕ}
    (ha : 0 < a) (hd : 2*(a : ℝ) ≤ d) (hK : d < K) :
    0 < (∏ j ∈ Finset.range a, (K-d+2*j)/(K+d-2*j-2)) ∧
      (∏ j ∈ Finset.range a, (K-d+2*j)/(K+d-2*j-2)) < 1 := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range a) :
      0 < (K-d+2*j)/(K+d-2*j-2) ∧ (K-d+2*j)/(K+d-2*j-2) < 1 := by
    have hj' : (j : ℝ)+1 ≤ a := by
      exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have hnum : 0 < K-d+2*(j : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hless : K-d+2*(j : ℝ) < K+d-2*j-2 := by linarith
    have hden := hnum.trans hless
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hless⟩
  constructor
  · exact Finset.prod_pos (fun j hj => (hterm j hj).1)

  · simpa using Finset.prod_lt_prod_of_nonempty₀ (g := fun _ : ℕ => (1 : ℝ))
      (fun j hj => (hterm j hj).1) (fun j hj => (hterm j hj).2)
      (Finset.nonempty_range_iff.mpr ha.ne')

end PascalBalancedFiniteness

#print axioms PascalBalancedFiniteness.fourth_coefficient_difference
#print axioms PascalBalancedFiniteness.zero_offset_ratio
