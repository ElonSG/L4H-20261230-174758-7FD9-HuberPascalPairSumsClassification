import PascalCollisionAsymptotic
import Mathlib.Analysis.Calculus.Taylor

open Filter Set
open scoped Topology

namespace PascalCollisionAsymptotic

noncomputable section

private theorem quadratic_remainder {f : ℝ → ℝ} {l : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hd : HasDerivAt f l 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t - (f 0 + t*l)| ≤ C*t^2 := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hhalf : 0 < δ/2 := by positivity
  have hsub : Icc (0 : ℝ) (δ/2) ⊆ s := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2]
  have hdiff : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) (δ/2)) 0 :=
    uniqueDiffOn_Icc hhalf _ ⟨le_rfl, hhalf.le⟩
  have hderiv := hd.hasDerivWithinAt.derivWithin hdiff
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1) hhalf.le (hfs.mono hsub)
  refine ⟨max 1 C, by positivity, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds hhalf).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with t ht htd
  have h := hC t ⟨ht.le, htd.le⟩
  have hTaylor : taylorWithinEval f 1 (Icc (0 : ℝ) (δ/2)) 0 t = f 0 + t*l := by
    change taylorWithinEval f (0 + 1) (Icc (0 : ℝ) (δ/2)) 0 t = _
    rw [taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_one, hderiv]
    simp
  rw [hTaylor, Real.norm_eq_abs, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

private theorem smooth_residual {d a c : ℕ} {s b : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ 2 (residual d a c s b) 0 := by
  have hrel (k : ℕ) : ContDiffAt ℝ 2 (relative d k s b) 0 := by
    unfold relative
    refine contDiffAt_prod (fun j _ => ?_)
    unfold factor
    apply ContDiffAt.div <;> first | fun_prop | simpa using hs
  unfold residual
  exact (((contDiffAt_const (c := (1 : ℝ))).add (hrel d)).sub (hrel a)).sub (hrel (d-c))

/-- The residual on the asymptotic line vanishes quadratically in the inverse offset. -/
theorem center_residual_bound {d a c : ℕ} {r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ d)
    (hr : 1 < r) (he : 1+r^d-r^a-r^(d-c) = 0) :
    let α := 1/(r-1)
    let β := intercept d a c r
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), |residual d a c α β t| ≤ C*t^2 := by
  dsimp only
  let α : ℝ := 1/(r-1)
  let β : ℝ := intercept d a c r
  have hr₁ : 0 < r-1 := by linarith
  have hs : 0 < α := one_div_pos.mpr hr₁
  have hρ : r = (α+1)/α := by
    dsimp [α]
    field_simp [hr₁.ne']
    ring
  have hm : 0 < (r-1)*leadingSlope d a c r :=
    mul_pos hr₁ (leadingSlope_pos ha hc hac hr he)
  have hb : β*((r-1)*leadingSlope d a c r) = coefficient d a c r 0 := by
    dsimp [β, intercept]
    exact div_mul_cancel₀ _ hm.ne'
  have hcoef : coefficient d a c r β = 0 := by
    rw [coefficient_difference, mul_assoc, hb, sub_self]
  have hz : residual d a c α β 0 = 0 := by
    simpa [residual, relative_zero, ← hρ] using he
  have hd := residual_derivative (d := d) (a := a) (c := c) (b := β) hs.ne' hρ
  rw [hcoef, zero_div] at hd
  change ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), |residual d a c α β t| ≤ C*t^2
  simpa [hz] using quadratic_remainder (smooth_residual hs.ne') hd

private theorem smooth_scaled_residual {d a c : ℕ} {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => residual d a c p.1 0 p.2) (s, 0) := by
  have hrel (k : ℕ) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ => relative d k p.1 0 p.2) (s, 0) := by
    simp only [relative]
    refine contDiffAt_prod (fun j _ => ?_)
    simp only [factor]
    apply ContDiffAt.div <;> first | fun_prop | simpa using hs
  simp only [residual]
  exact (((contDiffAt_const (c := (1 : ℝ))).add (hrel d)).sub (hrel a)).sub (hrel (d-c))

private theorem horizontal_derivative {F : ℝ × ℝ → ℝ} {x t : ℝ}
    (h : DifferentiableAt ℝ F (x,t)) :
    HasDerivAt (fun y => F (y,t)) (fderiv ℝ F (x,t) (1,0)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

private theorem local_slope_bound {F : ℝ × ℝ → ℝ} {s m : ℝ}
    (hf : ContDiffAt ℝ 1 F (s,0)) (hm : 0 < m)
    (hd : HasDerivAt (fun x => F (x,0)) (-m) s) :
    ∃ δ > 0, ∀ x y t : ℝ, |x-s| < δ → |y-s| < δ → |t| < δ →
      (m/2)*|x-y| ≤ |F (x,t) - F (y,t)| := by
  let slope := fun p : ℝ × ℝ => fderiv ℝ F p (1,0)
  have h0 : slope (s,0) = -m :=
    (horizontal_derivative hf.differentiableAt_one).unique hd
  have hcont : ContinuousAt slope (s,0) :=
    (hf.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hneg : ∀ᶠ p in 𝓝 (s,0), slope p < -(m/2) := by
    apply hcont.eventually_lt continuousAt_const
    linarith
  have hdif := (hf.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hneg.and hdif)
  have hbox (u t : ℝ) (hu : |u-s| < δ) (ht : |t| < δ) :
      (u,t) ∈ Metric.ball (s,0) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨hu, ht⟩
  refine ⟨δ, hδ, fun x y t hx hy ht => ?_⟩
  suffices forward : ∀ u v : ℝ, |u-s| < δ → |v-s| < δ → u < v →
      (m/2)*|u-v| ≤ |F (u,t)-F (v,t)| by
    rcases lt_trichotomy x y with h | h | h
    · exact forward x y hx hy h
    · subst y
      simp
    · simpa only [abs_sub_comm y x, abs_sub_comm (F (y,t)) (F (x,t))] using
        forward y x hy hx h
  intro u v hu hv huv
  have hloc (z : ℝ) (hz : z ∈ Icc u v) :
      slope (z,t) < -(m/2) ∧ DifferentiableAt ℝ F (z,t) := by
    have hzu : |z-s| < δ := by
      rw [abs_lt] at hu hv ⊢
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact hball (hbox z t hzu ht)
  have hder (z : ℝ) (hz : z ∈ Icc u v) :
      HasDerivAt (fun w => F (w,t)) (slope (z,t)) z :=
    horizontal_derivative (hloc z hz).2
  obtain ⟨z, hz, hmean⟩ := exists_hasDerivAt_eq_slope (fun w => F (w,t))
    (fun w => slope (w,t)) huv
    (fun w hw => (hder w hw).continuousAt.continuousWithinAt)
    (fun w hw => hder w (Ioo_subset_Icc_self hw))
  have heq := (eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hmean
  have hmul := mul_lt_mul_of_pos_right (hloc z (Ioo_subset_Icc_self hz)).1
    (sub_pos.mpr huv)
  have h := neg_abs_le (F (v,t)-F (u,t))
  rw [abs_sub_comm (F (v,t)) (F (u,t))] at h
  rw [abs_of_neg (sub_neg.mpr huv)]
  nlinarith

private theorem comparison_derivative {d a c : ℕ} {s r : ℝ}
    (hs : s ≠ 0) (hr : r = (s+1)/s) :
    HasDerivAt (fun x => residual d a c x 0 0) (-(leadingSlope d a c r / s^2)) s := by
  have hratio : HasDerivAt (fun x : ℝ => (x+1)/x) (-(1/s^2)) s := by
    convert ((hasDerivAt_id' s).add_const 1).div (hasDerivAt_id' s) hs using 1
    ring
  have hp (k : ℕ) := hratio.fun_pow k
  have h := (((hp d).const_add 1).fun_sub (hp a)).fun_sub (hp (d-c))
  simp only [residual, relative_zero]
  convert h using 1
  rw [← hr]
  unfold leadingSlope
  ring

/-- For a fixed admissible shape, the affine approximation has an inverse-offset error. -/
theorem inverse_offset_strip {d a c : ℕ} {r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ d)
    (hr : 1 < r) (he : 1+r^d-r^a-r^(d-c) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ V : ℕ, ∀ v ≥ V, ∀ n i : ℕ,
      n=2*i+d+v →
      n.choose i+n.choose (i+d)=n.choose (i+a)+n.choose (i+(d-c)) →
      |(i : ℝ)-(v/(r-1)+intercept d a c r)| ≤ C/v := by
  let α : ℝ := 1/(r-1)
  let β := intercept d a c r
  let m := leadingSlope d a c r / α^2
  let F := fun p : ℝ × ℝ => residual d a c p.1 0 p.2
  have hr₁ : 0 < r-1 := by linarith
  have hs : 0 < α := one_div_pos.mpr hr₁
  have hρ : r = (α+1)/α := by
    dsimp [α]
    field_simp [hr₁.ne']
    ring
  have hm : 0 < m := div_pos (leadingSlope_pos ha hc hac hr he) (sq_pos_of_pos hs)
  obtain ⟨δ,hδ,hslope⟩ := local_slope_bound (F := F)
    (smooth_scaled_residual hs.ne') hm (comparison_derivative hs.ne' hρ)
  obtain ⟨C,hC,hres⟩ := center_residual_bound ha hc hac hr he
  obtain ⟨V,hV⟩ := eventual_narrow_strip ha hc hac hr he 1 one_pos
  have htend : Tendsto (fun v : ℕ => 1/(v : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall : ∀ᶠ v : ℕ in atTop, (|β|+1)*(1/(v : ℝ)) < δ := by
    have hlim := htend.const_mul (|β|+1)
    rw [mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds hδ)
  have hpos : ∀ᶠ v : ℕ in atTop, (1 : ℝ)/v ∈ Ioi (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with v hv
    change (0 : ℝ) < 1/(v : ℝ)
    exact one_div_pos.mpr (by exact_mod_cast hv)
  have ht := tendsto_nhdsWithin_iff.mpr ⟨htend,hpos⟩
  refine ⟨C/(m/2), by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [ht.eventually hres, hsmall, eventually_ge_atTop (max V 1)] with v hbound hδv hv
  intro n i hn heq
  have hv' : 0 < v := (le_max_right V 1).trans hv
  have hv₀ : (0 : ℝ) < v := by exact_mod_cast hv'
  let t : ℝ := 1/(v : ℝ)
  let x : ℝ := (i : ℝ)/v
  let y : ℝ := α+β*t
  have ht₀ : 0 < t := one_div_pos.mpr hv₀
  have hcenter : (v : ℝ)/(r-1) = α*v := by dsimp [α]; ring
  have happrox := hV v ((le_max_left V 1).trans hv) n i hn heq
  rw [hcenter] at happrox
  have hx : |x-α| < δ := by
    have h1 : x-α = (((i : ℝ)-(α*v+β))+β)*t := by
      dsimp [x,t]
      field_simp
      ring
    rw [h1, abs_mul, abs_of_pos ht₀]
    apply lt_of_le_of_lt _ hδv
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (by linarith : |(i : ℝ)-(α*v+β)|+|β| ≤ |β|+1)) ht₀.le
  have hy : |y-α| < δ := by
    rw [show y-α = β*t by dsimp [y]; ring, abs_mul, abs_of_pos ht₀]
    change (|β|+1)*t < δ at hδv
    linarith
  have htδ : |t| < δ := by
    rw [abs_of_pos ht₀]
    change (|β|+1)*t < δ at hδv
    nlinarith [abs_nonneg β]
  have shift (b : ℝ) : F (α+b*t,t) = residual d a c α b t := by
    have hrel (k : ℕ) : relative d k (α+b*t) 0 t = relative d k α b t := by
      unfold relative
      apply Finset.prod_congr rfl
      intro j _
      unfold factor
      congr 1 <;> ring
    simp only [F, residual, hrel]
  have hx0 : F (x,t) = 0 := by
    let b := (i : ℝ)-α*v
    have heq' : x = α+b*t := by dsimp [x,b,t]; field_simp; ring
    rw [heq', shift]
    have hstart : (i : ℝ) = α*v+b := by dsimp [b]; ring
    dsimp only [t]
    unfold residual relative
    simp only [factor_at_affine hv' hstart]
    exact relative_residual_zero_of_collision hn hac heq
  have hrate := hslope x y t hx hy htδ
  rw [hx0, zero_sub, abs_neg, show F (y,t) = residual d a c α β t from shift β] at hrate
  have hupper : (m/2)*|x-y| ≤ C*t^2 := hrate.trans hbound
  have hscale : x-y = ((i : ℝ)-(α*v+β))*t := by
    dsimp [x,y,t]
    field_simp
  rw [hscale, abs_mul, abs_of_pos ht₀, ← mul_assoc, sq, ← mul_assoc C] at hupper
  have hcancel := le_of_mul_le_mul_right hupper ht₀
  rw [hcenter, div_right_comm]
  apply (le_div_iff₀ (by positivity : 0 < m/2)).mpr
  rw [mul_comm _ (m/2)]
  simpa only [t, mul_one_div] using hcancel

end

end PascalCollisionAsymptotic

#print axioms PascalCollisionAsymptotic.center_residual_bound
#print axioms PascalCollisionAsymptotic.inverse_offset_strip
