/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalCollisionAsymptotic

namespace PascalClearedResidual

open Finset

def weight {R : Type*} [CommRing R] (d : ℕ) (i t : R) (k : ℕ) : R :=
  (∏ j ∈ range k, (i+t+2*(d : R)-(j : R))) * (∏ j ∈ Ico k d, (i+(j : R)+1))

def residual {R : Type*} [CommRing R] (d : ℕ) (i t : R) (a b : ℕ) : R :=
  weight d i t 0 + weight d i t d - weight d i t a - weight d i t b

private noncomputable def ratioProduct (d t k : ℕ) (i : ℝ) : ℝ :=
  ∏ j ∈ range k, PascalCollisionAsymptotic.stepRatio d (t+d) j i

private noncomputable def normalized (d t a b : ℕ) (i : ℝ) : ℝ :=
  1 + ratioProduct d t d i - ratioProduct d t a i - ratioProduct d t b i

private theorem weight_zero (d : ℕ) (i t : ℝ) :
    weight d i t 0 = ∏ j ∈ range d, (i+(j : ℝ)+1) := by
  simp [weight, Nat.Ico_zero_eq_range]

private theorem weight_zero_pos {d : ℕ} {i t : ℝ} (hi : 0 ≤ i) :
    0 < weight d i t 0 := by
  rw [weight_zero]
  exact prod_pos (fun j _ => by positivity)

private theorem scaled_prefix {d t k : ℕ} {i : ℝ} (hi : 0 ≤ i) (hk : k ≤ d) :
    ratioProduct d t k i * weight d i (t : ℝ) 0 = weight d i (t : ℝ) k := by
  rw [weight_zero]
  unfold ratioProduct weight
  simp only [PascalCollisionAsymptotic.stepRatio, Nat.cast_add]
  have hnum : (∏ j ∈ range k, (i+((t : ℝ)+d)+d-(j : ℝ))) =
      ∏ j ∈ range k, (i+t+2*(d : ℝ)-(j : ℝ)) := by
    apply prod_congr rfl
    intro j hj
    ring
  rw [prod_div_distrib, hnum, ← prod_range_mul_prod_Ico (fun j : ℕ => i+(j : ℝ)+1) hk]
  have hp : (∏ j ∈ range k, (i+(j : ℝ)+1)) ≠ 0 :=
    (prod_pos (fun j _ => by positivity)).ne'
  field_simp

private theorem scaled {d t a b : ℕ} {i : ℝ} (hi : 0 ≤ i) (ha : a ≤ d) (hb : b ≤ d) :
    normalized d t a b i * weight d i (t : ℝ) 0 =
      residual d i (t : ℝ) a b := by
  unfold normalized residual
  rw [sub_mul,sub_mul,add_mul,one_mul,scaled_prefix hi le_rfl,
    scaled_prefix hi ha,scaled_prefix hi hb]

private theorem residual_cast (d i t a b : ℕ) :
    ((residual d (i : ℤ) (t : ℤ) a b : ℤ) : ℝ) = residual d (i : ℝ) (t : ℝ) a b := by
  push_cast [residual, weight]
  rfl

theorem collision_iff {d n i t a b : ℕ} (hn : n=2*i+t+2*d) (ha : a ≤ d) (hb : b ≤ d) :
    n.choose i+n.choose (i+d) = n.choose (i+a)+n.choose (i+b) ↔
      residual d (i : ℤ) (t : ℤ) a b = 0 := by
  have row : n = 2*i+d+(t+d) := by omega
  have H (k : ℕ) (hk : k ≤ d) :
      ratioProduct d t k i * (n.choose i : ℝ) = n.choose (i+k) :=
    PascalCollisionAsymptotic.relative_binomial row hk
  have interp : normalized d t a b i * (n.choose i : ℝ) =
      (n.choose i : ℝ)+(n.choose (i+d) : ℝ) -
        (n.choose (i+a) : ℝ)-(n.choose (i+b) : ℝ) := by
    unfold normalized
    rw [sub_mul,sub_mul,add_mul,one_mul,H d le_rfl,H a ha,H b hb]
  have hscale := scaled (d := d) (t := t) (i := (i : ℝ)) (by positivity) ha hb
  have hpos : 0 < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ n)
  have hw := weight_zero_pos (d := d) (t := (t : ℝ)) (i := (i : ℝ)) (by positivity)
  constructor
  · intro he
    have he' : (n.choose i : ℝ)+n.choose (i+d) = n.choose (i+a)+n.choose (i+b) := by
      exact_mod_cast he
    have hz : normalized d t a b i * (n.choose i : ℝ) = 0 := by linarith only [interp, he']
    have hz' := (mul_eq_zero.mp hz).resolve_right hpos.ne'
    rw [hz',zero_mul,← residual_cast] at hscale
    exact_mod_cast hscale.symm
  · intro he
    rw [← residual_cast,he,Int.cast_zero] at hscale
    have hz := (mul_eq_zero.mp hscale).resolve_right hw.ne'
    rw [hz,zero_mul] at interp
    exact_mod_cast (show (n.choose i : ℝ)+n.choose (i+d) =
      n.choose (i+a)+n.choose (i+b) by linarith only [interp])

private theorem normalized_pos {d i t a b : ℕ} (ha : a ≤ d) (hb : b ≤ d)
    (h : 0 < residual d (i : ℤ) (t : ℤ) a b) : 0 < normalized d t a b i := by
  have hr : 0 < ((residual d (i : ℤ) (t : ℤ) a b : ℤ) : ℝ) := by exact_mod_cast h
  rw [residual_cast,← scaled (i := (i : ℝ)) (by positivity) ha hb] at hr
  exact pos_of_mul_pos_left hr (weight_zero_pos (d := d) (t := (t : ℝ)) (i := (i : ℝ)) (by positivity)).le

private theorem normalized_neg {d i t a b : ℕ} (ha : a ≤ d) (hb : b ≤ d)
    (h : residual d (i : ℤ) (t : ℤ) a b < 0) : normalized d t a b i < 0 := by
  have hr : ((residual d (i : ℤ) (t : ℤ) a b : ℤ) : ℝ) < 0 := by exact_mod_cast h
  rw [residual_cast,← scaled (i := (i : ℝ)) (by positivity) ha hb] at hr
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg hn (weight_zero_pos (by positivity)).le)) hr

private theorem compare {d t a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < d)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (normalized d t a b x ≤ 0 → normalized d t a b y < 0) ∧
      (0 ≤ normalized d t a b y → 0 < normalized d t a b x) := by
  let c := d-b
  have hc : 0 < c := by dsimp [c]; omega
  have hsum : a+c ≤ d := by dsimp [c]; omega
  have hdiff : d-c=b := by dsimp [c]; omega
  simpa only [normalized,ratioProduct,hdiff] using
    PascalCollisionAsymptotic.compare_real_starts ha hc hsum (t+d) (by omega) x y hx hxy

theorem no_root_of_bracket {d t a b l : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < d)
    (hL : 0 < residual d (l : ℤ) (t : ℤ) a b)
    (hR : residual d ((l+1 : ℕ) : ℤ) (t : ℤ) a b < 0) (i : ℕ) :
    residual d (i : ℤ) (t : ℤ) a b ≠ 0 := by
  have pL := normalized_pos (i := l) (by omega : a ≤ d) (by omega : b ≤ d) hL
  have nR := normalized_neg (i := l+1) (by omega : a ≤ d) (by omega : b ≤ d) hR
  intro hz
  have hh := scaled (d := d) (t := t) (i := (i : ℝ)) (by positivity) (by omega : a ≤ d) (by omega : b ≤ d)
  rw [← residual_cast,hz,Int.cast_zero] at hh
  have hf := (mul_eq_zero.mp hh).resolve_right (weight_zero_pos (by positivity)).ne'
  rcases (show i < l ∨ i=l ∨ i=l+1 ∨ l+1 < i by omega) with h | h | h | h
  · have hh := (compare (t := t) (x := (i : ℝ)) (y := (l : ℝ)) ha hab hb
      (by positivity) (by exact_mod_cast h)).2 pL.le
    exact hh.ne' hf
  · subst i
    exact pL.ne' hf
  · subst i
    exact nR.ne hf
  · have hh := (compare (t := t) (x := ((l+1 : ℕ) : ℝ)) (y := (i : ℝ)) ha hab hb
      (by positivity) (by exact_mod_cast h)).1 nR.le
    exact hh.ne hf

theorem no_root_of_initial_negative {d t a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < d) (h : residual d (0 : ℤ) (t : ℤ) a b < 0) (i : ℕ) :
    residual d (i : ℤ) (t : ℤ) a b ≠ 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact h.ne
  have comp := compare (t := t) (x := 0) (y := (i : ℝ)) ha hab hb
    (by norm_num) (by exact_mod_cast hi)
  have hneg := normalized_neg (i := 0) (by omega : a ≤ d) (by omega : b ≤ d) h
  have hni : normalized d t a b i < 0 := comp.1 (by simpa using hneg.le)
  intro hz
  have hh := scaled (d := d) (t := t) (i := (i : ℝ)) (by positivity) (by omega : a ≤ d) (by omega : b ≤ d)
  rw [← residual_cast,hz,Int.cast_zero] at hh
  exact hni.ne ((mul_eq_zero.mp hh).resolve_right (weight_zero_pos (by positivity)).ne')

theorem unique_root {d t a b i l : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < d)
    (hi : residual d (i : ℤ) (t : ℤ) a b = 0)
    (hl : residual d (l : ℤ) (t : ℤ) a b = 0) : i=l := by
  have root (k : ℕ) (hk : residual d (k : ℤ) (t : ℤ) a b = 0) :
      normalized d t a b (k : ℝ) = 0 := by
    have hs := scaled (d := d) (t := t) (i := (k : ℝ)) (by positivity)
      (by omega : a ≤ d) (by omega : b ≤ d)
    rw [← residual_cast,hk,Int.cast_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_right (weight_zero_pos (by positivity)).ne'
  rcases lt_trichotomy i l with h | h | h
  · have hcmp := compare (t := t) (x := (i : ℝ)) (y := (l : ℝ)) ha hab hb
      (by positivity) (by exact_mod_cast h)
    exact ((hcmp.1 (root i hi).le).ne (root l hl)).elim
  · exact h
  · have hcmp := compare (t := t) (x := (l : ℝ)) (y := (i : ℝ)) ha hab hb
      (by positivity) (by exact_mod_cast h)
    exact ((hcmp.1 (root l hl).le).ne (root i hi)).elim

end PascalClearedResidual

#print axioms PascalClearedResidual.collision_iff
#print axioms PascalClearedResidual.no_root_of_bracket
