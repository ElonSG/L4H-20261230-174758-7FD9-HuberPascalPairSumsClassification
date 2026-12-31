import PascalCollisionAsymptotic

namespace PascalCollisionAsymptotic

private def spanThreeCubic (x y : ℤ) : ℤ :=
  x^3-x+y^3-y-2*y*(y+1)*(x+1)

theorem span_three_cubic_clearing (i v : ℤ) :
    (i+1)*(i+2)*(i+3) + (i+v+1)*(i+v+2)*(i+v+3)
      - 2*(i+v+2)*(i+v+3)*(i+3) =
      spanThreeCubic (i+2) (i+v+2) := by
  unfold spanThreeCubic
  ring

theorem span_three_leading_form (x y : ℚ) :
    x^3 + y^3 - 2*x*y^2 = (x-y)*(x^2+x*y-y^2) := by ring

theorem span_three_line_identity (x u : ℚ) :
    x^3-x + (x+u)^3-(x+u) - 2*(x+u)*(x+u+1)*(x+1) =
      (-u-4)*x^2 + (u^2-6*u-4)*x + u*(u-3)*(u+1) := by ring

theorem span_three_no_line (u : ℚ) :
    ¬ ((-u-4)=0 ∧ (u^2-6*u-4)=0) := by
  rintro ⟨hu,h⟩
  have : u = -4 := by linarith
  norm_num [this] at h

theorem span_three_exact_rows :
    spanThreeCubic 6 14 = 0 ∧ spanThreeCubic 6 13 = -154 ∧
      (19 : ℕ).choose 4 + (19 : ℕ).choose 7 = 2*(19 : ℕ).choose 6 ∧
      (18 : ℕ).choose 4 + (18 : ℕ).choose 7 < 2*(18 : ℕ).choose 6 := by
  norm_num [spanThreeCubic, Nat.choose]

private theorem power_difference {r : ℝ} {d c : ℕ} (hc : c ≤ d) :
    r^d-r^(d-c) = r^(d-c)*(r^c-1) := by
  rw [mul_sub, ← pow_add, Nat.sub_add_cancel hc, mul_one]

theorem comparison_root_lt_two {d a c : ℕ} {r : ℝ}
    (hc : 0 < c) (hac : a+c ≤ d) (hr : 1 < r)
    (he : 1+r^d-r^a-r^(d-c)=0) : r < 2 := by
  have hpos : 0 < r := by linarith
  have hpow : r^a ≤ r^(d-c) := pow_le_pow_right₀ hr.le (by omega)
  have hdiff := power_difference (r := r) (show c ≤ d by omega)
  by_contra! h
  have hbig : 1 ≤ r^c-1 := by
    have hpow' : r^1 ≤ r^c := pow_le_pow_right₀ hr.le hc
    simp only [pow_one] at hpow'
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbig (pow_nonneg hpos.le (d-c))
  rw [mul_one, ← hdiff] at hmul
  linarith

/-- When the comparison root satisfies the golden-ratio quadratic,
the only left-longer admissible shape is (3,2,1). -/
theorem golden_root_shape {d a c : ℕ} {r : ℝ}
    (hc : 0 < c) (hca : c < a) (hac : a+c ≤ d)
    (hr : 1 < r) (hgold : r^2-r-1=0)
    (he : 1+r^d-r^a-r^(d-c)=0) :
    d = 3 ∧ a = 2 ∧ c = 1 := by
  have hr₀ : 0 < r := by linarith
  have htwo : 2 < r^2 := by linarith
  have hdiff := power_difference (r := r) (show c ≤ d by omega)
  have hpow : r^a ≤ r^(d-c) := pow_le_pow_right₀ hr.le (by omega)
  have hc1 : c = 1 := by
    by_contra! h
    have hc2 : 2 ≤ c := by omega
    have hlarge : 1 ≤ r^c-1 := by
      have hp := pow_le_pow_right₀ hr.le hc2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlarge (pow_nonneg hr₀.le (d-c))
    rw [mul_one, ← hdiff] at hmul
    linarith
  have hlower : 2 ≤ a := by omega
  have hone : r*(r-1)=1 := by nlinarith
  have hb : 0 < d-c := by omega
  have hcPow : r^c = r := by rw [hc1, pow_one]
  rw [hcPow] at hdiff
  have hkey : r^(d-c-1) = r^a-1 := by
    have hp : r^(d-c) = r^(d-c-1)*r := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    rw [hp, mul_assoc, hone, mul_one] at hdiff
    linarith
  have hba : d-c = a := by
    by_contra! h
    have hp : r^a ≤ r^(d-c-1) := pow_le_pow_right₀ hr.le (by omega)
    linarith
  have hs : r^(a-2)=1 := by
    rw [hba] at hkey
    have hp : r^a = r^(a-1)*r := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    have hq : r^(a-1) = r^(a-2)*r := by rw [← pow_succ, show a-2+1 = a-1 by omega]
    calc
      r^(a-2) = r^(a-2)*(r*(r-1)) := by rw [hone, mul_one]
      _ = r^(a-1)*(r-1) := by rw [hq, mul_assoc]
      _ = r^a-r^(a-1) := by rw [mul_sub, mul_one, ← hp]
      _ = 1 := by linarith
  have ha : a = 2 := by
    by_contra! h
    have hp : r^1 ≤ r^(a-2) := pow_le_pow_right₀ hr.le (by omega)
    rw [pow_one, hs] at hp
    linarith
  exact ⟨by omega,ha,hc1⟩

end PascalCollisionAsymptotic

#print axioms PascalCollisionAsymptotic.span_three_no_line
#print axioms PascalCollisionAsymptotic.span_three_exact_rows
#print axioms PascalCollisionAsymptotic.comparison_root_lt_two
#print axioms PascalCollisionAsymptotic.golden_root_shape
