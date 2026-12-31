import PascalGapBound

namespace PascalGeometricWindow

open scoped BigOperators

private theorem not_separated {a b m : ℕ} {f g : ℕ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m)
    (hg : ∀ j ≤ m, 0 < g j)
    (hfSum : (∑ j ∈ Finset.range a, f j) = ∑ j ∈ Finset.Icc b m, f j)
    (hgSum : (∑ j ∈ Finset.range a, g j) = ∑ j ∈ Finset.Icc b m, g j) :
    ¬ ∀ j < m, f j * g (j+1) < g j * f (j+1) := by
  intro hstep
  have hmono : StrictMonoOn (fun j : ℕ => f j / g j) (Set.Iic m) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Iic
    intro j _ hj hnext
    have hj' : j < m := by simpa [Set.mem_Iic, Nat.succ_eq_add_one] using hnext
    exact (div_lt_div_iff₀ (hg j hj) (hg (j+1) hj')).2
      (by simpa [mul_comm] using hstep j hj')
  have hp (j) (hj : j ∈ Finset.range a) (k) (hk : k ∈ Finset.Icc b m) :
      f j * g k < g j * f k := by
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_Icc.mp hk
    have hjm : j ≤ m := by omega
    have h := hmono (show j ∈ Set.Iic m from hjm)
      (show k ∈ Set.Iic m from hk'.2) (show j < k by omega)
    simpa [mul_comm] using (div_lt_div_iff₀ (hg j hjm) (hg k hk'.2)).1 h
  have hs :
      (∑ j ∈ Finset.range a, f j) * (∑ k ∈ Finset.Icc b m, g k) <
      (∑ j ∈ Finset.range a, g j) * (∑ k ∈ Finset.Icc b m, f k) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr ha.ne')
    intro j hj
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hbm) (hp j hj)
  rw [← hgSum, ← hfSum] at hs
  simp [mul_comm] at hs

/-- If all adjacent ratios exceed a proposed geometric root, the gap sums disagree. -/
theorem ratio_lower {a b m : ℕ} {g : ℕ → ℝ} {r low : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m)
    (hr : 0 < r) (hg : ∀ j ≤ m, 0 < g j)
    (hgap : (∑ j ∈ Finset.range a, g j) = ∑ j ∈ Finset.Icc b m, g j)
    (hgeom : (∑ j ∈ Finset.range a, r ^ j) = ∑ j ∈ Finset.Icc b m, r ^ j)
    (hlow : ∀ j < m, low * g j ≤ g (j + 1)) :
    low ≤ r := by
  by_contra! h
  apply not_separated ha hab hbm (fun j _ => pow_pos hr j) hgap hgeom
  intro j hj
  rw [pow_succ, ← mul_assoc, mul_comm (g j) (r ^ j), mul_assoc, mul_comm (g j) r]
  exact mul_lt_mul_of_pos_left
    ((mul_lt_mul_of_pos_right h (hg j hj.le)).trans_le (hlow j hj)) (pow_pos hr j)

/-- If all adjacent ratios fall below a proposed geometric root, the gap sums disagree. -/
theorem ratio_upper {a b m : ℕ} {g : ℕ → ℝ} {r high : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m)
    (hr : 0 < r) (hg : ∀ j ≤ m, 0 < g j)
    (hgap : (∑ j ∈ Finset.range a, g j) = ∑ j ∈ Finset.Icc b m, g j)
    (hgeom : (∑ j ∈ Finset.range a, r ^ j) = ∑ j ∈ Finset.Icc b m, r ^ j)
    (hhigh : ∀ j < m, g (j + 1) ≤ high * g j) :
    r ≤ high := by
  by_contra! h
  apply not_separated ha hab hbm hg hgeom hgap
  intro j hj
  rw [pow_succ, mul_comm (g j), mul_assoc]
  exact mul_lt_mul_of_pos_left
    ((hhigh j hj).trans_lt (mul_lt_mul_of_pos_right h (hg j hj.le))) (pow_pos hr j)

/-- The comparison equation has a root above one when the left interval is longer. -/
theorem exists_geometric_root {a b m : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m) (hshort : m+1-b < a) :
    ∃ r : ℝ, 1 < r ∧
      (∑ j ∈ Finset.range a, r ^ j) = ∑ j ∈ Finset.Icc b m, r ^ j := by
  let F (r : ℝ) := (∑ j ∈ Finset.Icc b m, r ^ j) - ∑ j ∈ Finset.range a, r ^ j
  let t : ℝ := a + 1
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) a]
  have hneg : F 1 < 0 := by
    have hshort' : ((m+1-b : ℕ) : ℝ) < a := by exact_mod_cast hshort
    simpa [F, Nat.card_Icc, sub_neg] using hshort'
  have hleft : (∑ j ∈ Finset.range a, t ^ j) ≤ (a : ℝ)*t^(a-1) := by
    calc
      _ ≤ ∑ j ∈ Finset.range a, t^(a-1) := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_right₀ ht (by have := Finset.mem_range.mp hj; omega)
      _ = _ := by simp
  have hright : t^a ≤ ∑ j ∈ Finset.Icc b m, t ^ j := by
    refine (pow_le_pow_right₀ ht (hab.trans hbm)).trans ?_
    exact Finset.single_le_sum (fun j _ => pow_nonneg (by linarith) j)
      (Finset.mem_Icc.mpr ⟨hbm, le_rfl⟩)
  have hpos : 0 < F t := by
    have hp : 0 < t^(a-1) := pow_pos (by linarith) _
    have he : t^a = (a+1 : ℝ)*t^(a-1) := by
      conv_lhs => rw [show a = (a-1)+1 by omega]
      rw [pow_succ, mul_comm]
    dsimp [F]
    linarith
  have hcont : Continuous F := by unfold F; fun_prop
  obtain ⟨r, hr, hF⟩ := intermediate_value_Icc ht hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F 1) (F t) from ⟨hneg.le, hpos.le⟩)
  have hr' : 1 < r := by
    apply lt_of_le_of_ne hr.1
    intro h
    rw [← h] at hF
    linarith
  exact ⟨r, hr', by dsimp [F] at hF; linarith⟩

theorem geometric_root_unique {a b m : ℕ} {r s : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m) (hr : 0 < r) (hs : 0 < s)
    (hrSum : (∑ j ∈ Finset.range a, r ^ j) = ∑ j ∈ Finset.Icc b m, r ^ j)
    (hsSum : (∑ j ∈ Finset.range a, s ^ j) = ∑ j ∈ Finset.Icc b m, s ^ j) :
    r = s := by
  have compare {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
      (hxSum : (∑ j ∈ Finset.range a, x ^ j) = ∑ j ∈ Finset.Icc b m, x ^ j)
      (hySum : (∑ j ∈ Finset.range a, y ^ j) = ∑ j ∈ Finset.Icc b m, y ^ j) : x ≤ y := by
    apply ratio_lower ha hab hbm hy (fun j _ => pow_pos hx j) hxSum hySum
    intro j _
    exact le_of_eq (by rw [pow_succ, mul_comm x])
  exact le_antisymm (compare hr hs hrSum hsSum) (compare hs hr hsSum hrSum)

/-- The difference between the endpoints is uniformly bounded once the offset is at least twice the span. -/
theorem window_width {r v d : ℝ} (hr : 1 < r) (hd : 0 ≤ d) (hv : 2*d ≤ v) :
    let l := (v-d+1)/(v-d+3)
    (v+d-2*r)/(r-1) - (l*(v+2)-r*d)/(r-l) ≤
      4*r/(r-1)^2 + d*(1+r)/(r-1) := by
  dsimp only
  set l := (v-d+1)/(v-d+3) with hl
  have hvd : 0 < v-d+3 := by linarith
  have hl0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) hvd.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_iff₀ hvd]; linarith
  have hδ : v*(1-l) ≤ 4 := by
    have he : 1-l = 2/(v-d+3) := by rw [hl]; field_simp; ring
    rw [he, ← mul_div_assoc, div_le_iff₀ hvd]
    linarith
  have hden : 0 < r-1 := by linarith
  have hden' : 0 < r-l := by linarith
  have hδr : v*r*(1-l) ≤ 4*r := by
    have h := mul_le_mul_of_nonneg_right hδ (show 0 ≤ r by linarith)
    nlinarith only [h]
  have hA : v*r*(1-l)/((r-1)*(r-l)) ≤ 4*r/(r-1)^2 := by
    apply (div_le_div_of_nonneg_right hδr (mul_nonneg hden.le hden'.le)).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith) hden.le
  have hB : (r*d)/(r-l) ≤ (r*d)/(r-1) :=
    div_le_div_of_nonneg_left (by positivity) hden (by linarith)
  have hdrop₁ : (v+d-2*r)/(r-1) ≤ (v+d)/(r-1) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have hdrop₂ : (l*v-r*d)/(r-l) ≤ (l*(v+2)-r*d)/(r-l) :=
    div_le_div_of_nonneg_right (by linarith) hden'.le
  have he :
      (v+d)/(r-1) - (l*v-r*d)/(r-l) =
        v*r*(1-l)/((r-1)*(r-l)) + d/(r-1) + r*d/(r-l) := by
    field_simp
    ring
  have he' : d/(r-1) + r*d/(r-1) = d*(1+r)/(r-1) := by rw [← add_div]; ring
  linarith

private theorem step_bounds {i v d j : ℝ} (hi : 0 ≤ i) (hv : d ≤ v)
    (hj : 0 ≤ j) (hjd : j+2 ≤ d) :
    let l := (v-d+1)/(v-d+3)
    let q := ((v+d-2*j-3)/(v+d-2*j-1))*((i+v+d-j)/(i+j+2))
    l*((i+v+2)/(i+d)) ≤ q ∧ q ≤ (i+v+d)/(i+2) := by
  dsimp only
  have hbase : 0 < v-d+3 := by linarith
  have hgap : 0 < v+d-2*j-1 := by linarith
  have hd : 0 < i+d := by linarith
  have hnext : 0 < i+j+2 := by linarith
  have hlow₁ : (v-d+1)/(v-d+3) ≤ (v+d-2*j-3)/(v+d-2*j-1) := by
    rw [div_le_div_iff₀ hbase hgap]
    nlinarith
  have hhigh₁ : (v+d-2*j-3)/(v+d-2*j-1) ≤ 1 := by
    rw [div_le_iff₀ hgap]
    linarith
  have hlow₂ : (i+v+2)/(i+d) ≤ (i+v+d-j)/(i+j+2) := by
    rw [div_le_div_iff₀ hd hnext]
    nlinarith [mul_nonneg (show 0 ≤ d-j-2 by linarith)
      (show 0 ≤ 2*i+v+d+2 by linarith)]
  have hhigh₂ : (i+v+d-j)/(i+j+2) ≤ (i+v+d)/(i+2) := by
    rw [div_le_div_iff₀ hnext (show 0 < i+2 by linarith)]
    nlinarith [mul_nonneg hj (show 0 ≤ 2*i+v+d+2 by linarith)]
  constructor
  · exact mul_le_mul hlow₁ hlow₂ (div_nonneg (by linarith) hd.le)
      (div_nonneg (by linarith) hgap.le)
  · simpa only [one_mul] using mul_le_mul hhigh₁ hhigh₂
      (div_nonneg (by linarith) hnext.le) (show (0 : ℝ) ≤ 1 by norm_num)

/-- The two positive gap sums agree at a collision in the admissible half-row. -/
theorem binomial_window {n i m a c v : ℕ}
    (hv : m+1 ≤ v) (hn : n = 2*i+(m+1)+v)
    (hc : 0 < c) (hca : c < a) (hac : a+c ≤ m+1)
    (he : n.choose i + n.choose (i+(m+1)) =
      n.choose (i+a) + n.choose (i+(m+1-c))) :
    let d : ℝ := (m : ℝ)+1
    let l := ((v : ℝ)-d+1)/(v-d+3)
    ∃ r : ℝ, 1 < r ∧
      (∑ j ∈ Finset.range a, r ^ j) = (∑ j ∈ Finset.Icc (m+1-c) m, r ^ j) ∧
      (l*(v+2)-r*d)/(r-l) ≤ (i : ℝ) ∧
      (i : ℝ) ≤ (v+d-2*r)/(r-1) := by
  let b := m+1-c
  have hb : b ≤ m := by dsimp [b]; omega
  have hleft : a ≤ b := by dsimp [b]; omega
  have ha : 0 < a := by omega
  obtain ⟨r, hr, hgeom⟩ := exists_geometric_root ha hleft hb (by dsimp [b]; omega)
  let d : ℝ := (m : ℝ)+1
  let l := ((v : ℝ)-d+1)/(v-d+3)
  let B (j : ℕ) : ℝ := ((n : ℝ)+1)*n.choose (i+j)
  let z (j : ℕ) : ℝ := (n+1).choose (i+j+1)
  let g (j : ℕ) := B (j+1)-B j
  have hvr : d ≤ (v : ℝ) := by dsimp [d]; exact_mod_cast hv
  have hir : (0 : ℝ) ≤ i := by positivity
  have hrec (j : ℕ) (hj : j ≤ m) :
      z (j+1)*((i : ℝ)+j+2) = z j*((i : ℝ)+v+d-j) :=
    PascalGapDrop.normalized_binomial_step hn hj
  have hscale (j : ℕ) : B j = z j*((i : ℝ)+j+1) := PascalGapDrop.scaled_binomial n i j
  have hstep (j : ℕ) (hj : j ≤ m) :
      g j = ((v : ℝ)+d-2*j-1)*z j := by
    dsimp only [g]
    rw [hscale, hscale, Nat.cast_add, Nat.cast_one]
    linarith only [hrec j hj]
  have hpositive (j : ℕ) (hj : j ≤ m) : 0 < g j := by
    have hjr : (j : ℝ) ≤ m := by exact_mod_cast hj
    rw [hstep j hj]
    exact mul_pos (by dsimp [d] at hvr ⊢; linarith)
      (by dsimp [z]; exact_mod_cast Nat.choose_pos (by omega : i+j+1 ≤ n+1))
  have hgap : (∑ j ∈ Finset.range a, g j) = ∑ j ∈ Finset.Icc b m, g j := by
    have he' : B 0 + B (m+1) = B a + B b := by
      have h := congrArg (fun k : ℕ => ((n : ℝ)+1)*(k : ℝ)) he
      push_cast at h
      simpa [B, b, mul_add] using h
    change (∑ j ∈ Finset.range a, (B (j+1)-B j)) = _
    have hinterval : Finset.Icc b m = Finset.Ico b (m+1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [Finset.sum_range_sub, hinterval, Finset.sum_Ico_eq_sub _ (by omega)]
    change _ = (∑ j ∈ Finset.range (m+1), (B (j+1)-B j)) -
      ∑ j ∈ Finset.range b, (B (j+1)-B j)
    rw [Finset.sum_range_sub, Finset.sum_range_sub]
    linarith
  have hquot (j : ℕ) (hj : j < m) :
      g (j+1) = (((v : ℝ)+d-2*j-3)/(v+d-2*j-1))*
        (((i : ℝ)+v+d-j)/(i+j+2))*g j := by
    have hjr : (j : ℝ)+1 ≤ m := by exact_mod_cast hj
    have hgap₀ : (0 : ℝ) < v+d-2*j-1 := by dsimp [d] at hvr ⊢; linarith
    have hi₀ : (0 : ℝ) < i+j+2 := by positivity
    have hz : z (j+1) = (((i : ℝ)+v+d-j)/(i+j+2))*z j := by
      rw [div_mul_eq_mul_div, eq_div_iff hi₀.ne']
      simpa [mul_comm] using hrec j hj.le
    rw [hstep _ hj, hstep j hj.le, hz, Nat.cast_succ]
    field_simp
    ring
  have hbnd (j : ℕ) (hj : j < m) :
      l*(((i : ℝ)+v+2)/(i+d))*g j ≤ g (j+1) ∧
      g (j+1) ≤ (((i : ℝ)+v+d)/(i+2))*g j := by
    have hjr : (j : ℝ)+1 ≤ m := by exact_mod_cast hj
    obtain ⟨hl, hh⟩ := step_bounds hir hvr (Nat.cast_nonneg (α := ℝ) j)
      (by dsimp [d]; linarith)
    rw [hquot j hj]
    exact ⟨mul_le_mul_of_nonneg_right hl (hpositive j hj.le).le,
      mul_le_mul_of_nonneg_right hh (hpositive j hj.le).le⟩
  have hlo := ratio_lower ha hleft hb (by linarith : 0 < r) hpositive hgap hgeom
    (fun j hj => (hbnd j hj).1)
  have hhi := ratio_upper ha hleft hb (by linarith : 0 < r) hpositive hgap hgeom
    (fun j hj => (hbnd j hj).2)
  have hl1 : l ≤ 1 := by dsimp [l]; rw [div_le_iff₀ (by linarith)]; linarith
  have hiD : 0 < (i : ℝ)+d := by dsimp [d]; positivity
  have hi₂ : 0 < (i : ℝ)+2 := by positivity
  refine ⟨r, hr, hgeom, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hiD] at hlo
    apply (div_le_iff₀ (show 0 < r-l by linarith)).2
    nlinarith only [hlo]
  · rw [le_div_iff₀ hi₂] at hhi
    apply (le_div_iff₀ (show 0 < r-1 by linarith)).2
    nlinarith only [hhi]

#print axioms exists_geometric_root
#print axioms geometric_root_unique
#print axioms window_width
#print axioms binomial_window

end PascalGeometricWindow
