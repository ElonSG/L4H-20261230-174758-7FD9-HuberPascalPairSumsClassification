/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalSpanFourForms
import PascalCollisionAsymptotic

namespace PascalSpanFour

def weight {R : Type*} [Ring R] (i t : R) : ℕ → R
  | 0 => w0 i
  | 1 => w1 i t
  | 2 => w2 i t
  | 3 => w3 i t
  | _ => w4 i t

def residual {R : Type*} [Ring R] (i t : R) (a b : ℕ) : R :=
  weight i t 0 + weight i t 4 - weight i t a - weight i t b

private noncomputable def prefixProduct (i : ℝ) (t k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, PascalCollisionAsymptotic.stepRatio 4 (t+4) j i

private noncomputable def normalized (i : ℝ) (t a b : ℕ) : ℝ :=
  1+prefixProduct i t 4-prefixProduct i t a-prefixProduct i t b

private theorem scaled_prefixProduct {i : ℝ} (hi : 0 ≤ i) (t k : ℕ) (hk : k ≤ 4) :
    prefixProduct i t k * w0 i = weight i (t : ℝ) k := by
  have h1 : i+1 ≠ 0 := by positivity
  have h2 : i+2 ≠ 0 := by positivity
  have h3 : i+3 ≠ 0 := by positivity
  have h4 : i+4 ≠ 0 := by positivity
  interval_cases k <;>
    (norm_num [prefixProduct, PascalCollisionAsymptotic.stepRatio, Finset.prod_range_succ,
      Nat.cast_add, weight, w0, w1, w2, w3, w4]; try (field_simp [h1,h2,h3,h4]; ring))

private theorem scaled_residual {i : ℝ} (hi : 0 ≤ i) (t a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
    normalized i t a b * w0 i = residual i (t : ℝ) a b := by
  unfold normalized residual
  rw [sub_mul,sub_mul,add_mul,one_mul,scaled_prefixProduct hi t 4 le_rfl,
    scaled_prefixProduct hi t a ha,scaled_prefixProduct hi t b hb]
  rfl

private theorem cast_residual (i t : ℕ) {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    (↑(residual (i : ℤ) (t : ℤ) a b) : ℝ) = residual (i : ℝ) (t : ℝ) a b := by
  interval_cases a <;> interval_cases b <;> simp [residual, weight, w0, w1, w2, w3, w4]

theorem collision_iff_residual {n i t a b : ℕ} (hn : n=2*i+t+8) (ha : a ≤ 4) (hb : b ≤ 4) :
    n.choose i+n.choose (i+4) = n.choose (i+a)+n.choose (i+b) ↔
    residual (i : ℤ) (t : ℤ) a b = 0 := by
  have row : n=2*i+4+(t+4) := by omega
  have H (k : ℕ) (hk : k ≤ 4) :
      prefixProduct i t k * (n.choose i : ℝ) = n.choose (i+k) :=
    PascalCollisionAsymptotic.relative_binomial row hk
  have interp : normalized i t a b * (n.choose i : ℝ) =
      (n.choose i : ℝ)+(n.choose (i+4) : ℝ)-(n.choose (i+a) : ℝ)-(n.choose (i+b) : ℝ) := by
    unfold normalized
    rw [sub_mul,sub_mul,add_mul,one_mul,H 4 le_rfl,H a ha,H b hb]
  have hscale := scaled_residual (by positivity : 0 ≤ (i : ℝ)) t a b ha hb
  have hpos : 0 < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ n)
  have hw : 0 < w0 (i : ℝ) := by unfold w0; positivity
  constructor
  · intro he
    have he' : (n.choose i : ℝ)+n.choose (i+4) = n.choose (i+a)+n.choose (i+b) := by
      exact_mod_cast he
    have hz : normalized i t a b * (n.choose i : ℝ) = 0 := by linarith only [interp,he']
    have hz' := (mul_eq_zero.mp hz).resolve_right hpos.ne'
    rw [hz',zero_mul,← cast_residual i t ha hb] at hscale
    exact_mod_cast hscale.symm
  · intro he
    rw [← cast_residual i t ha hb,he,Int.cast_zero] at hscale
    have hz := (mul_eq_zero.mp hscale).resolve_right hw.ne'
    rw [hz,zero_mul] at interp
    exact_mod_cast (show (n.choose i : ℝ)+n.choose (i+4) =
      n.choose (i+a)+n.choose (i+b) by linarith only [interp])

private theorem normalized_pos {i t a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4)
    (h : 0 < residual (i : ℤ) (t : ℤ) a b) : 0 < normalized i t a b := by
  have hr : 0 < (↑(residual (i : ℤ) (t : ℤ) a b) : ℝ) := by exact_mod_cast h
  rw [cast_residual i t ha hb,← scaled_residual (by positivity) t a b ha hb] at hr
  exact pos_of_mul_pos_left hr (by unfold w0; positivity)

private theorem normalized_neg {i t a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4)
    (h : residual (i : ℤ) (t : ℤ) a b < 0) : normalized i t a b < 0 := by
  have hr : (↑(residual (i : ℤ) (t : ℤ) a b) : ℝ) < 0 := by exact_mod_cast h
  rw [cast_residual i t ha hb,← scaled_residual (by positivity) t a b ha hb] at hr
  by_contra! hp
  exact (not_lt_of_ge (mul_nonneg hp (by unfold w0; positivity))) hr

theorem no_root_of_bracket {t a b l : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 4)
    (hL : 0 < residual (l : ℤ) (t : ℤ) a b)
    (hR : residual ((l+1 : ℕ) : ℤ) (t : ℤ) a b < 0) (i : ℕ) :
    residual (i : ℤ) (t : ℤ) a b ≠ 0 := by
  let c := 4-b
  have hc : 0 < c := by dsimp [c]; omega
  have hsum : a+c ≤ 4 := by dsimp [c]; omega
  have hdiff : 4-c=b := by dsimp [c]; omega
  have compare {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
      (normalized x t a b ≤ 0 → normalized y t a b < 0) ∧
        (0 ≤ normalized y t a b → 0 < normalized x t a b) := by
    simpa only [normalized,prefixProduct,hdiff] using
      PascalCollisionAsymptotic.compare_real_starts ha hc hsum (t+4) (by omega) x y hx hxy
  have pL := normalized_pos (i := l) (by omega : a ≤ 4) (by omega : b ≤ 4) hL
  have nR := normalized_neg (i := l+1) (by omega : a ≤ 4) (by omega : b ≤ 4) hR
  intro hz
  have hh := scaled_residual (i := (i : ℝ)) (by positivity) t a b (by omega) (by omega)
  rw [← cast_residual i t (by omega) (by omega),hz,Int.cast_zero] at hh
  have hf := (mul_eq_zero.mp hh).resolve_right (by unfold w0; positivity)
  rcases (show i < l ∨ i=l ∨ i=l+1 ∨ l+1 < i by omega) with h | h | h | h
  · have hh := (compare (x := (i : ℝ)) (y := (l : ℝ)) (by positivity) (by exact_mod_cast h)).2 pL.le
    exact hh.ne' hf
  · subst i
    exact pL.ne' hf
  · subst i
    exact nR.ne hf
  · have hh := (compare (x := ((l+1 : ℕ) : ℝ)) (y := (i : ℝ)) (by positivity)
      (by exact_mod_cast h)).1 nR.le
    exact hh.ne hf

theorem no_root_of_initial_negative {t a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 4) (h : residual (0 : ℤ) (t : ℤ) a b < 0) (i : ℕ) :
    residual (i : ℤ) (t : ℤ) a b ≠ 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact h.ne
  let c := 4-b
  have hc : 0 < c := by dsimp [c]; omega
  have hsum : a+c ≤ 4 := by dsimp [c]; omega
  have hdiff : 4-c=b := by dsimp [c]; omega
  have comp := (PascalCollisionAsymptotic.compare_real_starts ha hc hsum (t+4)
    (by omega) 0 (i : ℝ) (by norm_num) (by exact_mod_cast hi)).1
  have hneg := normalized_neg (i := 0) (by omega : a ≤ 4) (by omega : b ≤ 4) h
  have hni : normalized i t a b < 0 := by
    simpa only [normalized,prefixProduct,hdiff] using (comp (by
      simpa only [normalized,prefixProduct,hdiff,Nat.cast_zero] using hneg.le))
  intro hz
  have hr := scaled_residual (i := (i : ℝ)) (by positivity) t a b (by omega) (by omega)
  rw [← cast_residual i t (by omega) (by omega),hz,Int.cast_zero] at hr
  exact hni.ne ((mul_eq_zero.mp hr).resolve_right (by unfold w0; positivity))
end PascalSpanFour
