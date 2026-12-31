import PascalSpanThreeRows

namespace PascalSpanThree

private theorem right_numerator_ne_zero {i h : ℤ} (hi : 0 ≤ i) (hh : 0 ≤ h) :
    (i+1)*(i+2)*(i+3)+(i+h+4)*(i+h+5)*(i+h+6) -
      2*(i+h+6)*(i+2)*(i+3) ≠ 0 := by
  intro hz
  have he : (h-1)*i^2+(3*h^2+20*h+13)*i+h^3+15*h^2+62*h+54 = 0 := by
    linear_combination hz
  by_cases hh0 : h = 0
  · rw [hh0] at he
    have hs : i ≤ 16 ∨ 17 ≤ i := by omega
    rcases hs with hlo | hhi
    · have hb := mul_nonneg (show 0 ≤ 16-i by omega) (show 0 ≤ i+3 by omega)
      nlinarith only [he, hb]
    · have hb := mul_nonneg (show 0 ≤ i-17 by omega) (show 0 ≤ i+4 by omega)
      nlinarith only [he, hb]
  · have hp : 1 ≤ h := by omega
    have ha : 0 ≤ (h-1)*i^2 := mul_nonneg (by omega) (sq_nonneg _)
    have hb : 0 ≤ (3*h^2+20*h+13)*i := by positivity
    have hc : 0 < h^3+15*h^2+62*h+54 := by positivity
    linarith only [he, ha, hb, hc]

theorem right_shape_no_collision {n i : ℕ} (hi : i+3 ≤ n/2) :
    n.choose i + n.choose (i+3) ≠ 2*n.choose (i+1) := by
  intro h
  let t := n-(2*i+6)
  have hrow : n = 2*i+3+(t+3) := by dsimp [t]; omega
  have hpair : n.choose i + n.choose (i+3) = n.choose (i+1) + n.choose (i+(3-2)) := by
    simpa [two_mul] using h
  have hr := PascalCollisionAsymptotic.relative_residual_zero_of_collision
    (a := 1) (c := 2) hrow (by decide) hpair
  norm_num [PascalCollisionAsymptotic.stepRatio, Finset.prod_range_succ,
    Nat.cast_add] at hr
  have h₁ : (i : ℝ)+1 ≠ 0 := by positivity
  have h₂ : (i : ℝ)+2 ≠ 0 := by positivity
  have h₃ : (i : ℝ)+3 ≠ 0 := by positivity
  field_simp [h₁, h₂, h₃] at hr
  have hz : ((i : ℤ)+1)*((i : ℤ)+2)*((i : ℤ)+3)
      + ((i : ℤ)+(t : ℤ)+4)*((i : ℤ)+(t : ℤ)+5)*((i : ℤ)+(t : ℤ)+6)
      - 2*((i : ℤ)+(t : ℤ)+6)*((i : ℤ)+2)*((i : ℤ)+3) = 0 := by
    exact_mod_cast (show ((i : ℝ)+1)*((i : ℝ)+2)*((i : ℝ)+3)
      + ((i : ℝ)+(t : ℝ)+4)*((i : ℝ)+(t : ℝ)+5)*((i : ℝ)+(t : ℝ)+6)
      - 2*((i : ℝ)+(t : ℝ)+6)*((i : ℝ)+2)*((i : ℝ)+3) = 0 by linear_combination hr)
  exact right_numerator_ne_zero (Int.natCast_nonneg i) (Int.natCast_nonneg t) hz

theorem balanced_shape {n i : ℕ} (hi : i+3 ≤ n/2) :
    n.choose i + n.choose (i+3) = n.choose (i+1) + n.choose (i+2) ↔
    n+3 = (n-(2*i+3))^2 := by
  let v := n-(2*i+3)
  have hrow : n = 2*i+3+v := by dsimp [v]; omega
  have hvr : (n : ℝ) = 2*(i : ℝ)+3+v := by exact_mod_cast hrow
  let prod := fun k : ℕ =>
    ∏ j ∈ Finset.range k, PascalCollisionAsymptotic.stepRatio 3 v j i
  have hpos : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ n)
  have hp₁ : prod 1 * (n.choose i : ℝ) = n.choose (i+1) :=
    PascalCollisionAsymptotic.relative_binomial hrow (by decide)
  have hp₂ : prod 2 * (n.choose i : ℝ) = n.choose (i+2) :=
    PascalCollisionAsymptotic.relative_binomial hrow (by decide)
  have hp₃ : prod 3 * (n.choose i : ℝ) = n.choose (i+3) :=
    PascalCollisionAsymptotic.relative_binomial hrow (by decide)
  have hfactor :
      (1+prod 3-prod 1-prod 2) * (((i : ℝ)+1)*((i : ℝ)+2)*((i : ℝ)+3)) =
        ((v : ℝ)^2-(n : ℝ)-3)*((n : ℝ)+1) := by
    have h₁ : (i : ℝ)+1 ≠ 0 := by positivity
    have h₂ : (i : ℝ)+2 ≠ 0 := by positivity
    have h₃ : (i : ℝ)+3 ≠ 0 := by positivity
    norm_num [prod, PascalCollisionAsymptotic.stepRatio, Finset.prod_range_succ]
    rw [hvr]
    field_simp [h₁, h₂, h₃]
    ring
  have hbase : ((i : ℝ)+1)*((i : ℝ)+2)*((i : ℝ)+3) ≠ 0 := by positivity
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  have hmul :
      (1+prod 3-prod 1-prod 2) * (n.choose i : ℝ) =
        (n.choose i : ℝ) + (n.choose (i+3) : ℝ) -
          (n.choose (i+1) : ℝ) - (n.choose (i+2) : ℝ) := by
    rw [sub_mul, sub_mul, add_mul, one_mul, hp₁, hp₂, hp₃]
  constructor
  · intro h
    have hh : (n.choose i : ℝ) + (n.choose (i+3) : ℝ) =
        (n.choose (i+1) : ℝ) + (n.choose (i+2) : ℝ) := by exact_mod_cast h
    have hz : (1+prod 3-prod 1-prod 2) * (n.choose i : ℝ) = 0 := by linarith only [hmul, hh]
    have hzero := (mul_eq_zero.mp hz).resolve_right hpos.ne'
    rw [hzero, zero_mul] at hfactor
    have hv := (mul_eq_zero.mp hfactor.symm).resolve_right hn
    exact_mod_cast (show (n : ℝ)+3 = (v : ℝ)^2 by linarith only [hv])
  · intro h
    have hh : (n : ℝ)+3 = (v : ℝ)^2 := by exact_mod_cast h
    have hz : (v : ℝ)^2-(n : ℝ)-3 = 0 := by linarith only [hh]
    rw [hz, zero_mul] at hfactor
    have hzero := (mul_eq_zero.mp hfactor).resolve_right hbase
    rw [hzero, zero_mul] at hmul
    exact_mod_cast (show (n.choose i : ℝ)+(n.choose (i+3) : ℝ) =
      (n.choose (i+1) : ℝ)+(n.choose (i+2) : ℝ) by linarith only [hmul])

theorem collision_iff (lists : PascalSpanThreeDescent.CurveLists)
    {n i a b : ℕ} (hi : i+3 ≤ n/2) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < 3) :
    n.choose i + n.choose (i+3) = n.choose (i+a) + n.choose (i+b) ↔
      (a = 1 ∧ b = 2 ∧ n+3 = (n-(2*i+3))^2) ∨
      (a = 2 ∧ b = 2 ∧ n = 19 ∧ i = 4) := by
  have hcases : (a=1 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=2) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · constructor
    · intro he
      exact (right_shape_no_collision hi (by simpa [two_mul] using he)).elim
    · intro he
      omega
  · simpa using balanced_shape hi
  · constructor
    · intro he
      exact Or.inr ⟨rfl,rfl,PascalSpanThreeDescent.folded_collision_only_row_nineteen
        lists hi (by simpa [two_mul] using he)⟩
    · rintro (⟨hbad,_⟩ | ⟨_,_,rfl,rfl⟩)
      · omega
      · simpa [two_mul] using PascalSpanThreeDescent.folded_row_nineteen_witness.2

end PascalSpanThree

#print axioms PascalSpanThree.right_shape_no_collision
#print axioms PascalSpanThree.balanced_shape

#print axioms PascalSpanThree.collision_iff
