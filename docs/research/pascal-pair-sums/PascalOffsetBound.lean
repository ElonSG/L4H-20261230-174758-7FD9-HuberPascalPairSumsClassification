import Mathlib

namespace PascalOffsetBound

open scoped BigOperators

theorem normalized_gap_increases {i d v j w u : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hjd : j ≤ d-2) (hv : d ≤ v)
    (hw : 0 < w)
    (hrec : u*(i+j+2) = w*(i+v+d-j)) :
    w < u := by
  have hpositive : 0 < i+j+2 := by linarith
  have hdiff : i+j+2 < i+v+d-j := by linarith
  apply lt_of_mul_lt_mul_right ?_ hpositive.le
  rw [hrec]
  exact mul_lt_mul_of_pos_left hdiff hw

private theorem left_weight_sum (v d : ℝ) (a : ℕ) :
    ∑ j ∈ Finset.range a, (v+d-2*(j : ℝ)-1) = a*(v+d-a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private theorem right_weight_sum (v d : ℝ) (c : ℕ) :
    ∑ j ∈ Finset.range c, (v-d+2*(j : ℝ)+1) = c*(v-d+c) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- Weighted index sums over the two end intervals. -/
theorem weighted_offset_bound {d a c v : ℤ}
    (hlarge : d*(a+c)-a^2-c^2 ≤ (c-a)*v) :
    a*(v+d-a) ≤ c*(v-d+c) := by
  nlinarith only [hlarge]

theorem weighted_strict_separation {a c : ℕ} {v d cut : ℝ}
    {left right : ℕ → ℝ}
    (ha : a ≤ d) (hc : 0 < c) (hv : d ≤ v) (hcut : 0 ≤ cut)
    (hleft : ∀ j < a, left j ≤ cut)
    (hright : ∀ j < c, cut < right j)
    (hoffset : d*(a+c)-(a : ℝ)^2-(c : ℝ)^2 ≤ ((c : ℝ)-a)*v) :
    (∑ j ∈ Finset.range a, (v+d-2*(j : ℝ)-1)*left j) <
      ∑ j ∈ Finset.range c, (v-d+2*(j : ℝ)+1)*right j := by
  have hL : ∀ j ∈ Finset.range a, 0 ≤ v+d-2*(j : ℝ)-1 := by
    intro j hj
    have hj' : (j : ℝ)+1 ≤ a := by
      exact_mod_cast Finset.mem_range.mp hj
    linarith
  have hR : ∀ j ∈ Finset.range c, 0 < v-d+2*(j : ℝ)+1 := by
    intro j _
    have hj : (0 : ℝ) ≤ j := by positivity
    linarith
  have hin : (a : ℝ)*(v+d-a) ≤ (c : ℝ)*(v-d+c) := by
    nlinarith only [hoffset]
  calc
    _ ≤ ∑ j ∈ Finset.range a, (v+d-2*(j : ℝ)-1)*cut := by
      exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hleft j (Finset.mem_range.mp hj)) (hL j hj)
    _ = (a : ℝ)*(v+d-a)*cut := by rw [←Finset.sum_mul, left_weight_sum]
    _ ≤ (c : ℝ)*(v-d+c)*cut := by exact mul_le_mul_of_nonneg_right hin hcut
    _ = ∑ j ∈ Finset.range c, (v-d+2*(j : ℝ)+1)*cut := by
      rw [←Finset.sum_mul, right_weight_sum]
    _ < _ := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hc))
      exact fun j hj => mul_lt_mul_of_pos_left
        (hright j (Finset.mem_range.mp hj)) (hR j hj)

#print axioms normalized_gap_increases
#print axioms weighted_strict_separation

end PascalOffsetBound
