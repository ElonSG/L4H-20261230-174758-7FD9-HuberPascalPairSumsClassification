import PascalSpanThreeDescent

namespace PascalSpanThreeDescent

theorem polynomial_of_folded_collision {n i : ℕ} (hi : i+3 ≤ n/2)
    (h : n.choose i + n.choose (i+3) = 2*n.choose (i+2)) :
    let t : ℤ := (n - (2*i+5) : ℕ)
    (t+6)*(i : ℤ)^2 + (-t^2+6*t+36)*(i : ℤ) - t^3 - 6*t^2 + 7*t + 54 = 0 := by
  let t := n-(2*i+5)
  have hrow : n = 2*i+3+(t+2) := by dsimp [t]; omega
  have hpair : n.choose i + n.choose (i+3) = n.choose (i+2) + n.choose (i+(3-1)) := by
    simpa [two_mul] using h
  have hr := PascalCollisionAsymptotic.relative_residual_zero_of_collision
    (a := 2) (c := 1) hrow (by decide) hpair
  norm_num [PascalCollisionAsymptotic.stepRatio, Finset.prod_range_succ,
    Nat.cast_add] at hr
  have h₁ : (i : ℝ)+1 ≠ 0 := by positivity
  have h₂ : (i : ℝ)+2 ≠ 0 := by positivity
  have h₃ : (i : ℝ)+3 ≠ 0 := by positivity
  field_simp [h₁, h₂, h₃] at hr
  change ((t : ℤ)+6)*(i : ℤ)^2 + (-(t : ℤ)^2+6*(t : ℤ)+36)*(i : ℤ)
    - (t : ℤ)^3 - 6*(t : ℤ)^2 + 7*(t : ℤ) + 54 = 0
  exact_mod_cast (show ((t : ℝ)+6)*(i : ℝ)^2 + (-(t : ℝ)^2+6*(t : ℝ)+36)*(i : ℝ)
    - (t : ℝ)^3 - 6*(t : ℝ)^2 + 7*(t : ℝ) + 54 = 0 by linear_combination -hr)

/-- The finite coordinate lists reproduced by Sage's elliptic-curve routines.
The third clause covers every x with denominator dividing four. -/
def CurveLists : Prop :=
  (∀ (x : ℤ) (y : ℚ), y^2 = (x : ℚ)^3-32*x-144 → x = 17) ∧
  (∀ (x : ℤ) (y : ℚ), y^2 = (x : ℚ)^3-8*x-18 → x = 11) ∧
  (∀ (x₄ : ℤ) (y : ℚ), y^2+y = ((x₄ : ℚ)/4)^3-18*(x₄/4 : ℚ)-61 →
    x₄ = 28 ∨ x₄ = 36 ∨ x₄ = 1161) ∧
  (∀ (x : ℤ) (y : ℚ), y^2 = (x : ℚ)^3-72*x-486 → x = 63)

theorem offsets_from_curve_lists (lists : CurveLists) {t y : ℕ}
    (ht : 0 < t) (hy : y^2 = t*cubic t) : t = 1 ∨ t = 2 ∨ t = 6 ∨ t = 75 := by
  obtain ⟨s,u,z,hs,htu,hc,_⟩ := twist_factorization ht hy
  unfold cubic at hc
  have hf : 5*(t : ℚ)^3+36*(t : ℚ)^2+80*(t : ℚ)+48 = (s : ℚ)*(z : ℚ)^2 := by
    exact_mod_cast hc
  rcases hs with rfl | rfl | rfl | rfl
  · have he := model_one (t := (t : ℚ)) (z := (z : ℚ)) (by simpa using hf)
    have hx := lists.1 (5*(t : ℤ)+12) (5*(z : ℚ)) (by push_cast; exact he)
    exact Or.inl (by omega)
  · have he := model_two (t := (t : ℚ)) (z := (z : ℚ)) (by simpa using hf)
    have htq : (t : ℚ) = 2*(u : ℚ)^2 := by exact_mod_cast htu
    have hxq : (5*(t : ℚ)+12)/2 = ((5*(u : ℤ)^2+6 : ℤ) : ℚ) := by
      push_cast
      rw [htq]
      ring
    rw [hxq] at he
    have hx := lists.2.1 (5*(u : ℤ)^2+6) (5*(z : ℚ)/2) he
    have hx' : ((5*(u : ℤ)^2+6 : ℤ) : ℚ) = 11 := by exact_mod_cast hx
    rw [← hxq] at hx'
    exact Or.inr (Or.inl (by exact_mod_cast (show (t : ℚ) = 2 by linarith)))
  · have he := model_three (t := (t : ℚ)) (z := (z : ℚ)) (by simpa using hf)
    have hxq : 3*(5*(t : ℚ)+12)/4 = ((3*(5*(t : ℤ)+12) : ℤ) : ℚ)/4 := by push_cast; ring
    rw [hxq] at he
    rcases lists.2.2.1 (3*(5*(t : ℤ)+12)) ((45*(z : ℚ)-4)/8) he with hx | hx | hx
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · have he := model_six (t := (t : ℚ)) (z := (z : ℚ)) (by simpa using hf)
    have htq : (t : ℚ) = 6*(u : ℚ)^2 := by exact_mod_cast htu
    have hxq : 3*(5*(t : ℚ)+12)/2 = ((45*(u : ℤ)^2+18 : ℤ) : ℚ) := by
      push_cast
      rw [htq]
      ring
    rw [hxq] at he
    have hx := lists.2.2.2 (45*(u : ℤ)^2+18) (45*(z : ℚ)/2) he
    have hx' : ((45*(u : ℤ)^2+18 : ℤ) : ℚ) = 63 := by exact_mod_cast hx
    rw [← hxq] at hx'
    exact Or.inr (Or.inr (Or.inl (by exact_mod_cast (show (t : ℚ) = 6 by linarith))))

theorem folded_collision_only_row_nineteen (lists : CurveLists) {n i : ℕ}
    (hi : i+3 ≤ n/2) (h : n.choose i + n.choose (i+3) = 2*n.choose (i+2)) :
    n = 19 ∧ i = 4 := by
  let t := n-(2*i+5)
  have ht : 0 < t := by dsimp [t]; omega
  have hp := polynomial_of_folded_collision hi h
  change ((t : ℤ)+6)*(i : ℤ)^2 + (-(t : ℤ)^2+6*(t : ℤ)+36)*(i : ℤ)
    - (t : ℤ)^3 - 6*(t : ℤ)^2 + 7*(t : ℤ)+54 = 0 at hp
  let d : ℤ := 2*((t : ℤ)+6)*(i : ℤ) - (t : ℤ)^2 + 6*(t : ℤ)+36
  have hd : d^2 = (t : ℤ)*(5*(t : ℤ)^3+36*(t : ℤ)^2+80*(t : ℤ)+48) :=
    discriminant_identity (i : ℤ) (t : ℤ) hp
  have hc : (t : ℤ)*(5*(t : ℤ)^3+36*(t : ℤ)^2+80*(t : ℤ)+48) = (↑(t*cubic t) : ℤ) := by
    unfold cubic
    push_cast
    ring
  have hy : d.natAbs^2 = t*cubic t := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs (hd.trans hc)
  obtain ⟨ht6,hi4⟩ := candidate_starts (offsets_from_curve_lists lists ht hy) hp
  exact ⟨by dsimp [t] at ht6; omega, hi4⟩

theorem folded_row_nineteen_witness :
    (4 : ℕ)+3 ≤ 19/2 ∧ (19 : ℕ).choose 4 + (19 : ℕ).choose 7 = 2*(19 : ℕ).choose 6 := by
  norm_num [Nat.choose]

end PascalSpanThreeDescent

#print axioms PascalSpanThreeDescent.folded_collision_only_row_nineteen
#print axioms PascalSpanThreeDescent.folded_row_nineteen_witness
