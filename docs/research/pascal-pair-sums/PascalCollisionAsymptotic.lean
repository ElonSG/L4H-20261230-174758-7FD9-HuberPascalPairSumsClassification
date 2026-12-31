import PascalGeometricWindow

open scoped BigOperators Topology
open Filter

namespace PascalCollisionAsymptotic

noncomputable section

/-- The ratio of successive binomial coefficients along a scaled affine start. -/
def factor (d j : ℕ) (s b t : ℝ) : ℝ :=
  (s+1+(b+d-j)*t)/(s+(b+j+1)*t)

/-- Product giving the coefficient at offset k relative to the starting coefficient. -/
def relative (d k : ℕ) (s b t : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, factor d j s b t

/-- The derivative at zero of a single normalized factor. -/
def first (d j : ℕ) (ρ b : ℝ) : ℝ :=
  (b+d-j)-ρ*(b+j+1)

def correction (d k : ℕ) (ρ b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ρ^(k-1)*first d j ρ b

theorem relative_zero {d k : ℕ} {s b : ℝ} :
    relative d k s b 0 = ((s+1)/s)^k := by
  simp [relative, factor, div_pow]

theorem relative_derivative {d k : ℕ} {s ρ b : ℝ}
    (hs : s ≠ 0) (hρ : ρ = (s+1)/s) :
    HasDerivAt (relative d k s b) (correction d k ρ b / s) 0 := by
  have hfactor (j : ℕ) :
      HasDerivAt (factor d j s b) (first d j ρ b / s) 0 := by
    have hn := ((hasDerivAt_id' (0 : ℝ)).const_mul (b+d-j)).const_add (s+1)
    have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul (b+j+1)).const_add s
    have h := hn.div hd (by simpa using hs)
    simp only [mul_one, mul_zero, add_zero] at h
    unfold factor
    convert h using 1
    rw [hρ]
    unfold first
    field_simp
  have result := HasDerivAt.fun_finsetProd
    (u := Finset.range k) (fun j _ => hfactor j)
  unfold relative
  convert result using 1
  unfold correction
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp [factor, ← hρ, Finset.card_erase_of_mem hj, mul_div_assoc]

def residual (d a c : ℕ) (s b t : ℝ) : ℝ :=
  1+relative d d s b t-relative d a s b t-relative d (d-c) s b t

def coefficient (d a c : ℕ) (ρ b : ℝ) : ℝ :=
  correction d d ρ b-correction d a ρ b-correction d (d-c) ρ b

theorem residual_derivative {d a c : ℕ} {s ρ b : ℝ}
    (hs : s ≠ 0) (hρ : ρ = (s+1)/s) :
    HasDerivAt (residual d a c s b) (coefficient d a c ρ b / s) 0 := by
  have hd := relative_derivative (d := d) (k := d) (b := b) hs hρ
  have ha := relative_derivative (d := d) (k := a) (b := b) hs hρ
  have hc := relative_derivative (d := d) (k := d-c) (b := b) hs hρ
  unfold residual
  convert ((hd.const_add 1).sub ha).sub hc using 1
  simp only [coefficient, sub_div]

open Set in
theorem positive_of_positive_derivative {f : ℝ → ℝ} {k : ℝ}
    (h : HasDerivAt f k 0) (hzero : f 0 = 0) (hk : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  have hquot := h.tendsto_slope_zero_right.eventually (eventually_gt_nhds hk)
  filter_upwards [hquot, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hqt ht
  have ht' : 0 < t := ht
  simp only [zero_add, hzero, sub_zero, smul_eq_mul] at hqt
  exact pos_of_mul_pos_right hqt (inv_nonneg.mpr ht'.le)

private theorem distance_from_int {x : ℝ} (hx : Irrational x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℤ, δ ≤ |x-(z : ℝ)| := by
  let f := ⌊x⌋
  have hlow : (f : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (by
    intro he
    exact hx.ne_rational f 1 (by simpa using he.symm))
  have hhigh : x < (f : ℝ)+1 := Int.lt_floor_add_one x
  refine ⟨min (x-f) (f+1-x), lt_min (sub_pos.mpr hlow) (sub_pos.mpr hhigh), ?_⟩
  intro z
  by_cases hzf : z ≤ f
  · have hz : (z : ℝ) ≤ f := by exact_mod_cast hzf
    exact (min_le_left _ _).trans ((by linarith : x-(f : ℝ) ≤ x-z).trans (le_abs_self _))
  · have hz : (f : ℝ)+1 ≤ z := by exact_mod_cast (show f+1 ≤ z by omega)
    exact (min_le_right _ _).trans ((by linarith : (f : ℝ)+1-x ≤ -(x-z)).trans (neg_le_abs _))

/-- Integer points close enough to a line with irrational slope have no short positive gaps. -/
theorem separates_short_gaps {α β : ℝ} (hα : Irrational α) (H : ℕ) :
    ∃ ε > (0 : ℝ), ∀ (v w : ℕ) (i j : ℤ), v < w → w-v ≤ H →
      |(i : ℝ)-(α*v+β)| < ε → |(j : ℝ)-(α*w+β)| < ε → False := by
  have uniform (H : ℕ) : ∃ δ > (0 : ℝ), ∀ k : ℕ, 0 < k → k ≤ H →
      ∀ z : ℤ, δ ≤ |α*k-(z : ℝ)| := by
    induction H with
    | zero => exact ⟨1, by norm_num, fun k hk hk0 => False.elim (by omega)⟩
    | succ H ih =>
      obtain ⟨δ, hδ, hdist⟩ := ih
      have hir : Irrational (α*(↑(H+1) : ℝ)) :=
        irrational_mul_natCast_iff.mpr ⟨by omega, hα⟩
      obtain ⟨δ', hδ', hdist'⟩ := distance_from_int hir
      refine ⟨min δ δ', lt_min hδ hδ', fun k hk hkH z => ?_⟩
      by_cases h : k ≤ H
      · exact (min_le_left _ _).trans (hdist k hk h z)
      · have hk' : k = H+1 := by omega
        subst k
        exact (min_le_right _ _).trans (hdist' z)
  obtain ⟨δ, hδ, hdist⟩ := uniform H
  refine ⟨δ/2, by positivity, ?_⟩
  intro v w i j hvw hH hi hj
  have hd := hdist (w-v) (by omega) hH (j-i)
  rw [Nat.cast_sub hvw.le, Int.cast_sub] at hd
  have he : α*((w : ℝ)-v)-((j : ℝ)-i) = ((i : ℝ)-(α*v+β))-((j : ℝ)-(α*w+β)) := by ring
  rw [he] at hd
  have htriangle := abs_sub ((i : ℝ)-(α*v+β)) ((j : ℝ)-(α*w+β))
  linarith


open Polynomial in
theorem irrational_comparison_root {d a b : ℕ} {r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (had : a < d) (hbd : b < d)
    (hr : 1 < r) (he : 1+r^d-r^a-r^b = 0) : Irrational r := by
  let p : ℤ[X] := X^d - X^a - X^b + 1
  have hp : p.Monic :=
    (((isMonicOfDegree_X_pow ℤ d).sub (by simpa using had)).sub
      (by simpa using hbd) |>.add_right (by simpa using (show 0 < d by omega))).monic
  have hc : p.coeff 0 = 1 := by
    simp [p, coeff_X_pow, Nat.ne_of_lt ha, Nat.ne_of_lt hb,
      Nat.ne_of_lt (show 0 < d by omega)]
  rintro ⟨q, hq⟩
  have heval : aeval q p = 0 := by
    have hqr : 1+(q : ℝ)^d-(q : ℝ)^a-(q : ℝ)^b = 0 := hq.symm ▸ he
    have hq' : 1+q^d-q^a-q^b = 0 := by exact_mod_cast hqr
    simp [p]
    linarith
  obtain ⟨z, hz, hdiv⟩ := exists_integer_of_is_root_of_monic hp heval
  rw [hc] at hdiv
  have hAbs : z.natAbs = 1 := Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hdiv)
  have hz' : r = (z : ℝ) := by rw [← hq, hz]; simp
  rw [hz'] at hr
  have hzgt : (1 : ℤ) < z := by exact_mod_cast hr
  omega

theorem comparison_polynomial {a b m : ℕ} {r : ℝ} (hb : b ≤ m)
    (he : (∑ j ∈ Finset.range a, r^j) = ∑ j ∈ Finset.Icc b m, r^j) :
    1+r^(m+1)-r^a-r^b = 0 := by
  have heq : Finset.Icc b m = Finset.Ico b (m+1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [heq, Finset.sum_Ico_eq_sub _ (by omega)] at he
  have h := congrArg (fun x : ℝ => x*(r-1)) he
  simp only [sub_mul, geom_sum_mul] at h
  linarith

theorem correction_difference (d k : ℕ) (r b : ℝ) :
    correction d k r b = correction d k r 0 - b*(r-1)*(↑k*r^(k-1)) := by
  unfold correction
  have h (j : ℕ) :
      r^(k-1)*first d j r b = r^(k-1)*first d j r 0 - b*(r-1)*r^(k-1) := by
    unfold first
    ring
  simp_rw [h, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

def leadingSlope (d a c : ℕ) (r : ℝ) : ℝ :=
  d*r^(d-1) - a*r^(a-1) - (d-c : ℕ)*r^((d-c)-1)

theorem coefficient_difference (d a c : ℕ) (r b : ℝ) :
    coefficient d a c r b = coefficient d a c r 0 - b*(r-1)*leadingSlope d a c r := by
  unfold coefficient leadingSlope
  rw [correction_difference d d r b, correction_difference d a r b,
    correction_difference d (d-c) r b]
  ring

/-- The comparison polynomial crosses strictly at its root above one. -/
theorem leadingSlope_pos {d a c : ℕ} {r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ d)
    (hr : 1 < r) (he : 1+r^d-r^a-r^(d-c) = 0) :
    0 < leadingSlope d a c r := by
  have hpow {j : ℕ} (hj : 0 < j) : r^j = r^(j-1)*r := by
    conv_lhs => rw [show j = j-1+1 by omega, pow_succ]
  -- The geometric equality, rather than the polynomial identity alone, supplies
  -- the strict derivative by comparing all left and right exponents.
  let left := Finset.range a
  let right := Finset.Icc (d-c) (d-1)
  have hco : right = Finset.Ico (d-c) d := by
    ext j
    simp only [right, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsum : (∑ j ∈ left, r^j) = ∑ j ∈ right, r^j := by
    dsimp only [left]
    rw [hco, Finset.sum_Ico_eq_sub _ (Nat.sub_le d c)]
    apply (mul_right_inj' (show r-1 ≠ 0 by linarith)).mp
    rw [mul_geom_sum, mul_sub, mul_geom_sum, mul_geom_sum]
    linarith
  have hdiff :
      0 < (∑ j ∈ right, (j : ℝ)*r^j) - ∑ j ∈ left, (j : ℝ)*r^j := by
    have hl : (∑ j ∈ left, (j : ℝ)*r^j) < (a : ℝ)*(∑ j ∈ left, r^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr ha⟩
      intro j hj
      exact mul_lt_mul_of_pos_right (by exact_mod_cast Finset.mem_range.mp hj)
        (pow_pos (by linarith : 0 < r) j)
    have hh : (a : ℝ)*(∑ j ∈ right, r^j) ≤ ∑ j ∈ right, (j : ℝ)*r^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_Icc.mp hj).1
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show a ≤ j by omega))
        (pow_nonneg (by linarith : 0 ≤ r) j)
    rw [← hsum] at hh
    exact sub_pos.mpr (hl.trans_le hh)
  have hf (t : ℝ) :
      1+t^d-t^a-t^(d-c) =
        (t-1)*((∑ j ∈ right, t^j) - ∑ j ∈ left, t^j) := by
    dsimp only [left]
    rw [hco, Finset.sum_Ico_eq_sub _ (Nat.sub_le d c)]
    rw [mul_sub, mul_sub, mul_geom_sum, mul_geom_sum, mul_geom_sum]
    ring
  have hp (j : ℕ) : HasDerivAt (fun t : ℝ => t^j) (↑j*r^(j-1)) r := by
    simpa only [mul_one] using (hasDerivAt_id' r).fun_pow j
  have hpoly : HasDerivAt (fun t : ℝ => 1+t^d-t^a-t^(d-c)) (leadingSlope d a c r) r := by
    exact (((hp d).const_add 1).fun_sub (hp a)).fun_sub (hp (d-c))
  have hright := HasDerivAt.fun_sum (u := right) (fun j _ => hp j)
  have hleft := HasDerivAt.fun_sum (u := left) (fun j _ => hp j)
  have hproduct := ((hasDerivAt_id' r).sub_const 1).fun_mul (hright.fun_sub hleft)
  rw [← hsum, sub_self, one_mul, zero_add] at hproduct
  have h := hpoly.unique (hproduct.congr_of_eventuallyEq
    (Filter.Eventually.of_forall hf))
  rw [h]
  apply mul_pos (by linarith)
  by_contra! hnon
  have hbad := mul_nonpos_of_nonpos_of_nonneg hnon (show 0 ≤ r by linarith)
  rw [sub_mul, Finset.sum_mul, Finset.sum_mul] at hbad
  have heq (j : ℕ) : ((j : ℝ)*r^(j-1))*r = j*r^j := by
    by_cases hj : j = 0
    · simp [hj]
    · rw [mul_assoc, ← hpow (Nat.pos_of_ne_zero hj)]
  simp_rw [heq] at hbad
  linarith


def intercept (d a c : ℕ) (r : ℝ) : ℝ :=
  coefficient d a c r 0 / ((r-1)*leadingSlope d a c r)

open Set in
/-- Binomial residuals on either side of the asymptotic line have opposite signs. -/
theorem eventual_affine_signs {d a c : ℕ} {r ε : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ d)
    (hr : 1 < r) (he : 1+r^d-r^a-r^(d-c) = 0) (hε : 0 < ε) :
    let α := 1/(r-1)
    let β := intercept d a c r
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < residual d a c α (β-ε) t ∧ residual d a c α (β+ε) t < 0 := by
  dsimp only
  let α : ℝ := 1/(r-1)
  let β : ℝ := intercept d a c r
  have hr₁ : 0 < r-1 := by linarith
  have hs : 0 < α := one_div_pos.mpr hr₁
  have hρ : r = (α+1)/α := by
    dsimp [α]
    field_simp [hr₁.ne']
    ring
  have hderiv_pos := leadingSlope_pos ha hc hac hr he
  let slopeFactor := (r-1)*leadingSlope d a c r
  have hm : 0 < slopeFactor := mul_pos hr₁ hderiv_pos
  have hb : β*slopeFactor = coefficient d a c r 0 := by
    dsimp [β, intercept, slopeFactor]
    exact div_mul_cancel₀ _ hm.ne'
  have cz (b : ℝ) : coefficient d a c r b = (β-b)*slopeFactor := by
    rw [sub_mul, hb, coefficient_difference]
    dsimp [slopeFactor]
    ring
  have zero_residual (b : ℝ) : residual d a c α b 0 = 0 := by
    simpa [residual, relative_zero, ← hρ] using he
  have minus := residual_derivative (d := d) (a := a) (c := c) (b := β-ε) hs.ne' hρ
  have plus := residual_derivative (d := d) (a := a) (c := c) (b := β+ε) hs.ne' hρ
  have hlo : 0 < coefficient d a c r (β-ε)/α := by
    rw [cz]
    exact div_pos (mul_pos (by linarith) hm) hs
  have hhi : 0 < -(coefficient d a c r (β+ε)/α) := by
    rw [cz]
    apply neg_pos.mpr (div_neg_of_neg_of_pos _ hs)
    exact mul_neg_of_neg_of_pos (by linarith) hm
  have hL := positive_of_positive_derivative minus (zero_residual _) hlo
  have hR := positive_of_positive_derivative plus.neg (by simp [zero_residual]) hhi
  filter_upwards [hL, hR] with t ht ht'
  exact ⟨ht, neg_pos.mp ht'⟩

theorem irrational_affine_slope {d a c : ℕ} {r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ d)
    (hr : 1 < r) (he : 1+r^d-r^a-r^(d-c) = 0) : Irrational (1/(r-1)) := by
  have h := irrational_comparison_root ha (show 0 < d-c by omega)
    (show a < d by omega) (show d-c < d by omega) hr he
  simpa only [one_div, Int.cast_one] using
    ((irrational_sub_intCast_iff (m := 1)).mpr h).inv


def stepRatio (d v j : ℕ) (x : ℝ) : ℝ :=
  (x+v+d-j)/(x+j+1)

theorem factor_at_affine {d j v : ℕ} {x s b : ℝ} (hv : 0 < v)
    (hx : x=s*v+b) :
    factor d j s b (1/(v : ℝ)) = stepRatio d v j x := by
  have hvr : (v : ℝ) ≠ 0 := by positivity
  unfold factor stepRatio
  rw [hx]
  have hn : ((s*v+b : ℝ)+v+d-j)/(v : ℝ) = s+1+(b+d-j)*(1/v) := by
    field_simp
    ring
  have hd : ((s*v+b : ℝ)+j+1)/(v : ℝ) = s+(b+j+1)*(1/v) := by
    field_simp
    ring
  rw [← hn, ← hd, div_div_div_cancel_right₀ hvr]

theorem relative_binomial {n i d v k : ℕ} (hn : n=2*i+d+v) (hk : k ≤ d) :
    (∏ j ∈ Finset.range k, stepRatio d v j i) * (n.choose i : ℝ) =
      n.choose (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkd : k < d := by omega
    have hi : (0 : ℝ) < i+k+1 := by positivity
    rw [Finset.prod_range_succ, mul_right_comm, ih hkd.le]
    have h := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq n (i+k))
    have hsub : n-(i+k) = i+v+d-k := by omega
    rw [hsub] at h
    push_cast [Nat.cast_sub (by omega : k ≤ i+v+d)] at h
    unfold stepRatio
    rw [← mul_div_assoc, div_eq_iff hi.ne', ← Nat.add_assoc]
    linarith only [h]

theorem relative_residual_zero_of_collision {n i d v a c : ℕ} (hn : n=2*i+d+v)
    (hac : a+c ≤ d)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+(d-c))) :
    1+(∏ j ∈ Finset.range d, stepRatio d v j i) -
      (∏ j ∈ Finset.range a, stepRatio d v j i) -
      (∏ j ∈ Finset.range (d-c), stepRatio d v j i) = 0 := by
  have hd := relative_binomial hn (k := d) le_rfl
  have ha := relative_binomial hn (k := a) (by omega)
  have hb := relative_binomial hn (k := d-c) (Nat.sub_le _ _)
  have hpos : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ n)
  have he' := congrArg (fun t : ℕ => (t : ℝ)) he
  push_cast at he'
  apply (mul_right_inj' hpos.ne').mp
  rw [mul_comm (n.choose i : ℝ), sub_mul, sub_mul, add_mul, one_mul, hd, ha, hb, mul_zero]
  linarith


private theorem decreasing_gap_quotients {m a b : ℕ} {gx gy : ℕ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m)
    (hx : ∀ j ≤ m, 0 < gx j) (hy : ∀ j ≤ m, 0 < gy j)
    (hstep : ∀ j < m, gy (j+1)/gy j < gx (j+1)/gx j) :
    (∑ k ∈ Finset.Icc b m, gy k)*(∑ j ∈ Finset.range a, gx j) <
      (∑ k ∈ Finset.Icc b m, gx k)*(∑ j ∈ Finset.range a, gy j) := by
  have hmono : StrictAntiOn (fun j : ℕ => gy j/gx j) (Set.Iic m) := by
    apply strictMonoOn_of_lt_succ (β := ℝᵒᵈ) Set.ordConnected_Iic
    intro j _ hj hnext
    have hj' : j < m := by simpa [Set.mem_Iic, Nat.succ_eq_add_one] using hnext
    change gy (j+1)/gx (j+1) < gy j/gx j
    apply (div_lt_div_iff₀ (hx (j+1) hj') (hx j hj)).2
    simpa only [mul_comm (gx (j+1))] using
      (div_lt_div_iff₀ (hy j hj) (hx j hj)).1 (hstep j hj')
  rw [mul_comm (∑ k ∈ Finset.Icc b m, gy k), mul_comm (∑ k ∈ Finset.Icc b m, gx k),
      Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr ha.ne')
  intro j hj
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hbm)
  intro k hk
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_Icc.mp hk
  have hjm : j ≤ m := by omega
  have h := hmono (show j ∈ Set.Iic m from hjm)
    (show k ∈ Set.Iic m from hk'.2) (show j < k by omega)
  simpa only [mul_comm] using (div_lt_div_iff₀ (hx k hk'.2) (hx j hjm)).1 h

private def realPrefix (d v : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, stepRatio d v j x

private def realGap (d v : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  realPrefix d v x (j+1)-realPrefix d v x j

private theorem realGap_formula {d v j : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    realGap d v x j = realPrefix d v x j * ((v+d-2*(j : ℝ)-1)/(x+j+1)) := by
  unfold realGap realPrefix
  rw [Finset.prod_range_succ, ← mul_sub_one]
  congr 1
  unfold stepRatio
  have h : (x+(j : ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

private theorem realGap_pos {d v j : ℕ} {x : ℝ} (hv : d ≤ v) (hj : j < d)
    (hx : 0 ≤ x) : 0 < realGap d v x j := by
  have hsv : (d : ℝ) ≤ v := by exact_mod_cast hv
  have hsj : (j : ℝ)+1 ≤ d := by exact_mod_cast hj
  rw [realGap_formula hx]
  apply mul_pos
  · unfold realPrefix
    apply Finset.prod_pos
    intro k hk
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast (Finset.mem_range.mp hk).le
    unfold stepRatio
    exact div_pos (by linarith) (by positivity)
  · exact div_pos (by linarith) (by positivity)

private theorem realGap_quotient {d v j : ℕ} {x : ℝ} (hv : d ≤ v)
    (hj : j+1 < d) (hx : 0 ≤ x) :
    realGap d v x (j+1)/realGap d v x j =
      ((v+d-2*(j : ℝ)-3)/(v+d-2*(j : ℝ)-1))*((x+v+d-j)/(x+j+2)) := by
  have hg := realGap_pos hv (show j < d by omega) hx
  have hweight : (v+d-2*(j : ℝ)-1) ≠ 0 := by
    have hvr : (d : ℝ) ≤ v := by exact_mod_cast hv
    have hjr : (j : ℝ)+2 ≤ d := by exact_mod_cast hj
    linarith
  have h1 : x+(j : ℝ)+1 ≠ 0 := by positivity
  have h2 : x+(j : ℝ)+2 ≠ 0 := by positivity
  apply (div_eq_iff hg.ne').2
  rw [realGap_formula hx, realGap_formula hx, realPrefix, Finset.prod_range_succ,
    ← realPrefix, Nat.cast_succ]
  unfold stepRatio
  -- Cancel the weight quotient before expanding the other denominators.
  have hw : ((v+d-2*(j : ℝ)-3)/(v+d-2*(j : ℝ)-1))*
      ((x+v+d-j)/(x+j+2))*
      (realPrefix d v x j*((v+d-2*(j : ℝ)-1)/(x+j+1))) =
      realPrefix d v x j*((x+v+d-j)/(x+j+1))*((v+d-2*(j : ℝ)-3)/(x+j+2)) := by
    field_simp [hweight, h1, h2]
  rw [hw]
  congr 1
  field_simp [h2]
  ring

/-- The sign of the normalized collision residual can cross zero only downwards. -/
theorem compare_real_starts {d a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ d)
    (v : ℕ) (hv : d ≤ v) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
    let F := fun z : ℝ => 1+(∏ j ∈ Finset.range d, stepRatio d v j z) -
      (∏ j ∈ Finset.range a, stepRatio d v j z) -
      (∏ j ∈ Finset.range (d-c), stepRatio d v j z)
    (F x ≤ 0 → F y < 0) ∧ (0 ≤ F y → 0 < F x) := by
  have hy : 0 ≤ y := hx.trans hxy.le
  let m := d-1
  let b := d-c
  let L (z : ℝ) := ∑ j ∈ Finset.range a, realGap d v z j
  let R (z : ℝ) := ∑ j ∈ Finset.Icc b m, realGap d v z j
  have hpos (z : ℝ) (hz : 0 ≤ z) : ∀ j ≤ m, 0 < realGap d v z j :=
    fun j hj => realGap_pos hv (by dsimp [m] at hj; omega) hz
  have hstep (j : ℕ) (hj : j < m) :
      realGap d v y (j+1)/realGap d v y j < realGap d v x (j+1)/realGap d v x j := by
    have hjd : j+1 < d := by dsimp [m] at hj; omega
    have hvr : (d : ℝ) ≤ v := by exact_mod_cast hv
    have hjr : (j : ℝ)+2 ≤ d := by exact_mod_cast hjd
    have hnon : 0 < (v+d-2*(j : ℝ)-3)/(v+d-2*(j : ℝ)-1) :=
      div_pos (by linarith) (by linarith)
    rw [realGap_quotient hv hjd hx, realGap_quotient hv hjd hy]
    apply mul_lt_mul_of_pos_left _ hnon
    rw [div_lt_div_iff₀ (by positivity : 0 < y+(j : ℝ)+2) (by positivity : 0 < x+(j : ℝ)+2)]
    nlinarith only [mul_pos (sub_pos.mpr hxy) (show 0 < (v : ℝ)+d-2*j-2 by linarith)]
  have hcross : R y*L x < R x*L y :=
    decreasing_gap_quotients ha (by dsimp [b]; omega) (by dsimp [b, m]; omega)
      (hpos x hx) (hpos y hy) hstep
  have hL (z : ℝ) (hz : 0 ≤ z) : 0 < L z :=
    Finset.sum_pos (fun j hj => hpos z hz j (by
      have hj' := Finset.mem_range.mp hj
      dsimp [m]; omega)) ⟨0, Finset.mem_range.mpr ha⟩
  have hcalc (z : ℝ) :
      1+(∏ j ∈ Finset.range d, stepRatio d v j z) -
        (∏ j ∈ Finset.range a, stepRatio d v j z) -
        (∏ j ∈ Finset.range b, stepRatio d v j z) = R z-L z := by
    have hco : Finset.Icc b m = Finset.Ico b d := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      dsimp [m]
      omega
    dsimp only [R, L, realGap]
    rw [hco, Finset.sum_Ico_eq_sub _ (by dsimp [b]; omega)]
    rw [Finset.sum_range_sub, Finset.sum_range_sub, Finset.sum_range_sub]
    change _ = _
    unfold realPrefix
    simp only [Finset.range_zero, Finset.prod_empty]
    ring
  dsimp only
  rw [hcalc x, hcalc y]
  constructor
  · intro h
    have h' : R x*L y ≤ L x*L y :=
      mul_le_mul_of_nonneg_right (sub_nonpos.mp h) (hL y hy).le
    have := lt_of_mul_lt_mul_right
      (show R y*L x < L y*L x by simpa [mul_comm] using hcross.trans_le h')
      (hL x hx).le
    linarith
  · intro h
    have h' : L y*L x ≤ R y*L x :=
      mul_le_mul_of_nonneg_right (sub_nonneg.mp h) (hL x hx).le
    have := lt_of_mul_lt_mul_right
      (show L x*L y < R x*L y from (mul_comm (L y) (L x)) ▸ h'.trans_lt hcross)
      (hL y hy).le
    linarith

/-- A first-order sign bracket and decreasing sign at real starts trap every integer collision. -/
theorem eventual_narrow_strip {a c d : ℕ} {r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ d)
    (hr : 1 < r) (he : 1+r^d-r^a-r^(d-c) = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ V : ℕ, ∀ v ≥ V, ∀ n i : ℕ,
      n=2*i+d+v →
      n.choose i+n.choose (i+d)=n.choose (i+a)+n.choose (i+(d-c)) →
      |(i : ℝ)-(v/(r-1)+intercept d a c r)| < ε := by
  intro ε hε
  let α : ℝ := 1/(r-1)
  let β := intercept d a c r
  have hα : 0 < α := one_div_pos.mpr (by linarith)
  have ht₀ : Tendsto (fun v : ℕ => 1/(v : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hgt : ∀ᶠ v : ℕ in atTop, (1 : ℝ)/v ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with v hv
    change (0 : ℝ) < 1/(v : ℝ)
    exact one_div_pos.mpr (by exact_mod_cast (show 0 < v by omega))
  have ht := tendsto_nhdsWithin_iff.mpr ⟨ht₀, hgt⟩
  have hsign := ht.eventually (eventual_affine_signs ha hc hac hr he hε)
  have hstart : ∀ᶠ v : ℕ in atTop, 0 ≤ α*v+(β-ε) := by
    have hmul : Tendsto (fun v : ℕ => α * (v : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hα
    exact (tendsto_atTop_add_const_right _ _ hmul).eventually_ge_atTop 0
  have hshape : ∀ᶠ v : ℕ in atTop, max d 1 ≤ v := eventually_ge_atTop _
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp (hsign.and (hstart.and hshape))
  refine ⟨V, ?_⟩
  intro v hv n i hn he'
  obtain ⟨⟨hlo, hhi⟩, hnon, hver⟩ := hV v hv
  have hv' : 0 < v := by omega
  let F := fun x : ℝ => 1+(∏ j ∈ Finset.range d, stepRatio d v j x) -
    (∏ j ∈ Finset.range a, stepRatio d v j x) -
    (∏ j ∈ Finset.range (d-c), stepRatio d v j x)
  have link (b : ℝ) : residual d a c α b (1/(v : ℝ)) = F (α*v+b) := by
    unfold residual relative F
    simp only [factor_at_affine hv' (rfl : α*v+b=α*v+b)]
  rw [link] at hlo hhi
  have he'' : F i = 0 := relative_residual_zero_of_collision hn hac he'
  have hdv : d ≤ v := (le_max_left d 1).trans hver
  have hlow : α*v+(β-ε) < i := by
    by_contra! h
    rcases lt_or_eq_of_le h with ht | ht
    · have hmon := (compare_real_starts ha hc hac v hdv i (α*v+(β-ε)) (by positivity) ht).1
        (show F i ≤ 0 by rw [he''])
      linarith
    · rw [← ht, he''] at hlo
      exact (lt_irrefl 0) hlo
  have hhigh : (i : ℝ) < α*v+(β+ε) := by
    by_contra! h
    rcases lt_or_eq_of_le h with ht | ht
    · have hbase : 0 ≤ α*v+(β+ε) := by linarith
      have hmon := (compare_real_starts ha hc hac v hdv (α*v+(β+ε)) i hbase ht).2
        (show 0 ≤ F i by rw [he''])
      linarith
    · rw [ht, he''] at hhi
      exact (lt_irrefl 0) hhi
  have hcast : (v : ℝ)/(r-1) = α*v := by dsimp [α]; ring
  rw [hcast, abs_lt]
  constructor <;> linarith


/-- At every fixed left-longer shape, large offsets of distinct collisions are arbitrarily far apart. -/
theorem large_collision_offsets_separated {d a c : ℕ}
    (hc : 0 < c) (hca : c < a) (hac : a+c ≤ d) (H : ℕ) :
    ∃ V : ℕ, ∀ v w : ℕ, V ≤ v → v < w → w-v ≤ H →
      ∀ n N i I : ℕ, n=2*i+d+v → N=2*I+d+w →
      n.choose i+n.choose (i+d)=n.choose (i+a)+n.choose (i+(d-c)) →
      N.choose I+N.choose (I+d)=N.choose (I+a)+N.choose (I+(d-c)) →
      False := by
  have ha : 0 < a := hc.trans hca
  let b := d-c
  let m := d-1
  have hab : a ≤ b := by dsimp [b]; omega
  have hbm : b ≤ m := by dsimp [b, m]; omega
  have hmc : m+1-b < a := by dsimp [m, b]; omega
  obtain ⟨r, hr, hgeom⟩ := PascalGeometricWindow.exists_geometric_root ha hab hbm hmc
  have hpoly := comparison_polynomial hbm hgeom
  have hdegree : m+1 = d := by dsimp [m]; omega
  rw [hdegree] at hpoly
  have he : 1+r^d-r^a-r^(d-c) = 0 := hpoly
  have hir := irrational_affine_slope ha hc hac hr he
  obtain ⟨ε, hε, hsep⟩ := separates_short_gaps (β := intercept d a c r) hir H
  obtain ⟨V, hV⟩ := eventual_narrow_strip ha hc hac hr he ε hε
  refine ⟨V, ?_⟩
  intro v w hv hvw hw n N i I hn hN hin hIn
  have hi := hV v hv n i hn hin
  have hI := hV w (hv.trans hvw.le) N I hN hIn
  apply hsep v w i I hvw hw
  · simpa only [Int.cast_natCast, one_div_mul_eq_div] using hi
  · simpa only [Int.cast_natCast, one_div_mul_eq_div] using hI


def offsetCount (S : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun v => v ∈ S)).card

/-- A set with eventually separated offsets has sublinear counting function. -/
theorem offsets_have_density_zero (S : Set ℕ)
    (hsep : ∀ H : ℕ, ∃ V : ℕ, ∀ v ∈ S, ∀ w ∈ S, V ≤ v → v < w → H < w-v) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ N ≥ K,
      (offsetCount S N : ℝ) < ε*(N : ℝ) := by
  classical
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (2/ε)
  have hq' : 2 < ε*(q : ℝ) := (div_lt_iff₀ hε).mp hq |> fun h => by
    simpa only [mul_comm] using h
  have hqp : 0 < q := by
    by_contra! h
    have : q = 0 := by omega
    simp [this] at hq'
    norm_num at hq'
  obtain ⟨V, hV⟩ := hsep q
  obtain ⟨K, hK⟩ := exists_nat_gt (2*((V : ℝ)+1)/ε)
  refine ⟨K, ?_⟩
  intro N hKN
  let hits := (Finset.range N).filter (fun v => v ∈ S)
  let early := hits.filter (fun v => v < V)
  let late := hits.filter (fun v => V ≤ v)
  have hpartition : early.card + late.card = hits.card := by
    simpa only [early, late, not_lt] using Finset.card_filter_add_card_filter_not
      (s := hits) (p := fun v => v < V)
  have hearly : early.card ≤ V := by
    rw [← Finset.card_range V]
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
  have hinj : Set.InjOn (fun v : ℕ => v/q) (↑late : Set ℕ) := by
    intro v hv w hw he
    have key (x) (hx : x ∈ late) : x ∈ S ∧ V ≤ x := by
      have ⟨ht, hs⟩ := Finset.mem_filter.mp hx
      exact ⟨(Finset.mem_filter.mp ht).2, hs⟩
    have contradict {x y : ℕ} (hx : x ∈ late) (hy : y ∈ late) (hxy : x < y)
        (hdiv : x/q = y/q) : False := by
      have hgap := hV x (key x hx).1 y (key y hy).1 (key x hx).2 hxy
      have hmodx := Nat.mod_lt x hqp
      have hmody := Nat.mod_lt y hqp
      have hx' := Nat.mod_add_div x q
      have hy' := Nat.mod_add_div y q
      rw [← hdiv] at hy'
      omega
    rcases lt_trichotomy v w with h | h | h
    · exact (contradict hv hw h he).elim
    · exact h
    · exact (contradict hw hv h he.symm).elim
  have hlate : late.card ≤ N/q+1 := by
    rw [← Finset.card_range (N/q+1)]
    calc
      late.card = (late.image (fun v : ℕ => v/q)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N/q+1)).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        have hvN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hvN.le))
  have hN : (0 : ℝ) < N := by
    have hk : 0 < (K : ℝ) := lt_trans (div_pos (by positivity) hε) hK
    exact hk.trans_le (by exact_mod_cast hKN)
  have hquot : ((N/q : ℕ) : ℝ) ≤ (N : ℝ)/(q : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hqp : (0 : ℝ) < q)]
    exact_mod_cast Nat.div_mul_le_self N q
  have hsmall : (N : ℝ)/(q : ℝ) < ε*(N : ℝ)/2 := by
    apply (div_lt_iff₀ (by exact_mod_cast hqp : (0 : ℝ) < q)).mpr
    nlinarith only [mul_pos (sub_pos.mpr hq') hN]
  have hfinite : (V : ℝ)+1 < ε*(N : ℝ)/2 := by
    have hk := (div_lt_iff₀ hε).mp hK
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hKN : (K : ℝ) ≤ N) hε.le
    linarith
  have hc₁ : (early.card : ℝ) ≤ V := by exact_mod_cast hearly
  have hc₂ : (late.card : ℝ) ≤ (N/q : ℕ)+1 := by exact_mod_cast hlate
  have hp : (early.card : ℝ) + late.card = hits.card := by exact_mod_cast hpartition
  change (hits.card : ℝ) < _
  linarith


theorem left_longer_collision_offsets_have_density_zero {d a c : ℕ}
    (hc : 0 < c) (hca : c < a) (hac : a+c ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ N ≥ K,
      let S : Set ℕ := {v | ∃ n i : ℕ, n=2*i+d+v ∧
        n.choose i+n.choose (i+d)=n.choose (i+a)+n.choose (i+(d-c))}
      (offsetCount S N : ℝ) < ε*(N : ℝ) := by
  classical
  let S : Set ℕ := {v | ∃ n i : ℕ, n=2*i+d+v ∧
    n.choose i+n.choose (i+d)=n.choose (i+a)+n.choose (i+(d-c))}
  have hsep (H : ℕ) : ∃ V : ℕ, ∀ v ∈ S, ∀ w ∈ S, V ≤ v → v < w → H < w-v := by
    obtain ⟨V, hV⟩ := large_collision_offsets_separated hc hca hac H
    refine ⟨V, ?_⟩
    intro v hv w hw hVv hvw
    rcases hv with ⟨n, i, hn, he⟩
    rcases hw with ⟨m, I, hm, he'⟩
    by_contra! h
    exact hV v w hVv hvw h n m i I hn hm he he'
  exact offsets_have_density_zero S hsep


private def spanSevenResidual (i v : ℤ) : ℤ :=
  let W (k : ℕ) : ℤ :=
    (∏ j ∈ Finset.range k, (i+v+7-(j : ℤ))) *
    ∏ j ∈ Finset.Ico k 7, (i+(j : ℤ)+1)
  W 0 + W 7 - W 2 - W 6

/-- Exact values at the test offsets on either side of the real zero. -/
theorem span_seven_examples :
    spanSevenResidual 7291 1000 = 4081603927415415428160 ∧
    spanSevenResidual 7292 1000 = -25187500838053270393920 ∧
    spanSevenResidual 74092 10000 = 17410832069017906850002721280 ∧
    spanSevenResidual 74093 10000 = -13611915858100202309231136000 := by
  norm_num [spanSevenResidual, Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ]


#print axioms span_seven_examples
#print axioms left_longer_collision_offsets_have_density_zero
#print axioms offsets_have_density_zero
#print axioms large_collision_offsets_separated
#print axioms eventual_narrow_strip
#print axioms residual_derivative
#print axioms eventual_affine_signs
#print axioms irrational_affine_slope
#print axioms irrational_comparison_root
#print axioms leadingSlope_pos
#print axioms separates_short_gaps

end

end PascalCollisionAsymptotic
