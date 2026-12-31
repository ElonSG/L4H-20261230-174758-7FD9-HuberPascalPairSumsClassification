import PascalCollisionStrip
import PascalCollisionAsymptotic
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

namespace PascalCollisionAsymptotic

open Polynomial

/-- Integer points in an inverse-offset strip about an irrational algebraic line
have gaps of order at least `V^(1/(D-1))` in a window above `V`. -/
theorem algebraic_strip_spacing {α β C : ℝ} {P : ℤ[X]}
    (hα : Irrational α) (hP : P ≠ 0)
    (hroot : eval α (map (algebraMap ℤ ℝ) P) = 0)
    (hdegree : 1 ≤ P.natDegree) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V v w : ℝ) (q : ℕ) (i j : ℤ),
      0 < V → V ≤ v → V ≤ w → w = v + (q+1 : ℕ) →
      |(i : ℝ) - (α*v+β)| ≤ C/v → |(j : ℝ) - (α*w+β)| ≤ C/w →
      V ≤ K * ((q : ℝ)+1)^(P.natDegree-1) := by
  obtain ⟨A, hA, happ⟩ := Liouville.exists_pos_real_of_irrational_root hα hP hroot
  refine ⟨2*C*A, by positivity, ?_⟩
  intro V v w q i j hV hv hw hq hi hj
  let Q : ℝ := (q : ℝ)+1
  let m : ℤ := j-i
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hdiff : w-v = Q := by push_cast at hq; dsimp [Q]; linarith
  have heq : (m : ℝ) - α*Q = ((j : ℝ)-(α*w+β)) - ((i : ℝ)-(α*v+β)) := by
    rw [← hdiff]
    push_cast [m]
    ring
  have hscaled : |(m : ℝ) - α*Q| ≤ 2*C/V := by
    rw [heq]
    calc
      _ ≤ |(j : ℝ)-(α*w+β)| + |(i : ℝ)-(α*v+β)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le ((j : ℝ)-(α*w+β)) 0 ((i : ℝ)-(α*v+β)))
      _ ≤ C/w+C/v := add_le_add hj hi
      _ ≤ C/V+C/V :=
        add_le_add (div_le_div_of_nonneg_left hC.le hV hw)
          (div_le_div_of_nonneg_left hC.le hV hv)
      _ = 2*C/V := by ring
  have hrational : |α - (m : ℝ)/Q| * Q = |(m : ℝ)-α*Q| := by
    calc
      _ = |(α - (m : ℝ)/Q) * Q| := by rw [abs_mul, abs_of_pos hQ]
      _ = |(m : ℝ) - α*Q| := by
        rw [sub_mul, div_mul_cancel₀ _ hQ.ne', abs_sub_comm]
  have hqpow : Q ^ P.natDegree = Q ^ (P.natDegree-1) * Q := by
    rw [← pow_succ, Nat.sub_add_cancel hdegree]
  have h := happ m q
  change 1 ≤ Q^P.natDegree * (|α-(m : ℝ)/Q| * A) at h
  rw [hqpow] at h
  have hrewritten :
      Q^(P.natDegree-1)*Q*(|α-(m : ℝ)/Q| * A) =
        (|(m : ℝ)-α*Q|)*(A*Q^(P.natDegree-1)) := by
    rw [← hrational]
    ring
  rw [hrewritten] at h
  have hfinal := h.trans
    (mul_le_mul_of_nonneg_right hscaled (show 0 ≤ A*Q^(P.natDegree-1) by positivity))
  have hs := (le_div_iff₀ hV).mp (show 1 ≤ (2*C*A*Q^(P.natDegree-1))/V by
    convert hfinal using 1
    ring)
  simpa only [one_mul] using hs

private def spanSevenIntegerResidual (i v : ℤ) : ℤ :=
  let W (k : ℕ) : ℤ :=
    (∏ j ∈ Finset.range k, (i+v+7-(j : ℤ))) *
    ∏ j ∈ Finset.Ico k 7, (i+(j : ℤ)+1)
  W 0 + W 7 - W 2 - W 6

/-- Exact residual signs around the real start at the next tested offset. -/
theorem span_seven_offset_twenty_thousand :
    spanSevenIntegerResidual 148318 20000 = 419982957629040940299254628000 ∧
    spanSevenIntegerResidual 148319 20000 = -1572047699718329216944302772800 := by
  norm_num [spanSevenIntegerResidual, Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ]

private theorem slope_polynomial {d a c : ℕ} {r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ d)
    (hr : 1 < r) (he : 1+r^d-r^a-r^(d-c) = 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ d-1 ∧
      eval (1/(r-1)) (map (algebraMap ℤ ℝ) P) = 0 := by
  let R : ℤ[X] := X^d - X^a - X^(d-c) + 1
  let S : ℤ[X] := R.comp (X+1)
  have hR : IsMonicOfDegree R d :=
    (((isMonicOfDegree_X_pow ℤ d).sub (by simpa using (show a < d by omega))).sub
      (by simpa using (show d-c < d by omega))).add_right
        (by simpa using (show 0 < d by omega))
  have hX : IsMonicOfDegree (X+1 : ℤ[X]) 1 :=
    (isMonicOfDegree_X ℤ).add_right (by simp)
  have hS : IsMonicOfDegree S d := by
    simpa only [mul_one] using hR.comp one_ne_zero hX
  have hs0 : S.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [R, S]
  have htr : 1 ≤ S.natTrailingDegree := by
    by_contra! h
    have hk : S.natTrailingDegree = 0 := by omega
    exact (coeff_natTrailingDegree_ne_zero.mpr hS.ne_zero) (hk.symm ▸ hs0)
  have hdeg : S.reverse.natDegree ≤ d-1 := by
    rw [reverse_natDegree, hS.natDegree_eq]
    omega
  have hs : 0 < r-1 := sub_pos.mpr hr
  let _ := invertibleOfNonzero hs.ne'
  have hev : eval₂ (algebraMap ℤ ℝ) (r-1) S = 0 := by
    simp only [S, eval₂_comp, eval₂_add, eval₂_X, eval₂_one, sub_add_cancel,
      R, eval₂_sub, eval₂_pow]
    linarith
  have hrev := (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℝ) (r-1) S).mpr hev
  rw [invOf_eq_inv, ← one_div, eval₂_eq_eval_map] at hrev
  have hne : S.reverse ≠ 0 := fun h => hS.ne_zero (reverse_eq_zero.mp h)
  refine ⟨S.reverse, hne, ?_, hdeg, hrev⟩
  by_contra! hlt
  have hzero : S.reverse.natDegree = 0 := by omega
  have hz := eq_C_of_natDegree_eq_zero hzero
  rw [hz, map_C, eval_C] at hrev
  have hz0 : S.reverse.coeff 0 = 0 := by
    change ((S.reverse.coeff 0 : ℤ) : ℝ) = 0 at hrev
    exact_mod_cast hrev
  exact hne (by rw [hz, hz0, C_0])

/-- Any two sufficiently large left-longer collision offsets are polynomially separated. -/
theorem left_longer_collision_spacing {d a c : ℕ}
    (hc : 0 < c) (hca : c < a) (hac : a+c ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∃ V : ℕ, ∀ v w : ℕ, V ≤ v → v < w →
      ∀ n N i j : ℕ, n=2*i+d+v → N=2*j+d+w →
      n.choose i+n.choose (i+d)=n.choose (i+a)+n.choose (i+(d-c)) →
      N.choose j+N.choose (j+d)=N.choose (j+a)+N.choose (j+(d-c)) →
      (v : ℝ) ≤ K*((w-v : ℕ) : ℝ)^(d-2) := by
  have ha : 0 < a := hc.trans hca
  let b := d-c
  let m := d-1
  have hab : a ≤ b := by dsimp [b]; omega
  have hbm : b ≤ m := by dsimp [b,m]; omega
  have hmc : m+1-b < a := by dsimp [m,b]; omega
  obtain ⟨r, hr, hgeom⟩ := PascalGeometricWindow.exists_geometric_root ha hab hbm hmc
  have hpoly := comparison_polynomial hbm hgeom
  rw [show m+1 = d by dsimp [m]; omega] at hpoly
  have hir := irrational_affine_slope ha hc hac hr hpoly
  obtain ⟨P,hP,hdeg,hmax,hroot⟩ := slope_polynomial ha hc hac hr hpoly
  obtain ⟨C,hC,V,hV⟩ := inverse_offset_strip ha hc hac hr hpoly
  obtain ⟨K,hK,hspace⟩ :=
    algebraic_strip_spacing (β := intercept d a c r) hir hP hroot hdeg hC
  refine ⟨K,hK,max V 1, ?_⟩
  intro v w hv hvw n N i j hn hN hi hj
  have hv₀ : 0 < v := (le_max_right V 1).trans hv
  have hVv := (le_max_left V 1).trans hv
  have hs₁ := hV v hVv n i hn hi
  have hs₂ := hV w (hVv.trans hvw.le) N j hN hj
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hvw)
  have hw : (w : ℝ) = (v : ℝ)+((q+1 : ℕ) : ℝ) := by
    exact_mod_cast (show w = v+(q+1) by omega)
  have hh := hspace v v w q i j (by exact_mod_cast hv₀) le_rfl
    (by exact_mod_cast hvw.le) hw
    (by simpa only [Int.cast_natCast, one_div_mul_eq_div] using hs₁)
    (by simpa only [Int.cast_natCast, one_div_mul_eq_div] using hs₂)
  have hpow : ((q : ℝ)+1)^(P.natDegree-1) ≤ ((q : ℝ)+1)^(d-2) := by
    apply pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) q])
    omega
  rw [hq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  exact hh.trans (mul_le_mul_of_nonneg_left hpow hK.le)

end PascalCollisionAsymptotic

#print axioms PascalCollisionAsymptotic.algebraic_strip_spacing
#print axioms PascalCollisionAsymptotic.span_seven_offset_twenty_thousand
#print axioms PascalCollisionAsymptotic.left_longer_collision_spacing
