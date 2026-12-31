/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalSpanFourBridge
import PascalSpanFourLarge

namespace PascalSpanFour

private theorem right_mixed {i t : ℕ} : residual (i : ℤ) (t : ℤ) 1 2 ≠ 0 := by
  by_cases h : t < 3
  · interval_cases t
    · exact no_root_of_bracket (a := 1) (b := 2) (l := 13)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 2) (l := 39)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 2) (l := 125)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · have he : (t : ℤ) = ((t : ℤ)-3)+3 := by ring
    rw [he]
    exact (right_mixed_pos (i := (i : ℤ)) (by positivity) (by omega)).ne'

private theorem equal_outer_gaps {i t : ℕ} : residual (i : ℤ) (t : ℤ) 1 3 ≠ 0 := by
  let v : ℤ := (t : ℤ)+4
  let x := (v*(v-1)-10)/2
  have hv : 4 ≤ v := by dsimp [v]; omega
  have hlin : 0 ≤ v*(v-1)-10 := by
    have hbound := mul_le_mul (show 4 ≤ v by omega) (show 3 ≤ v-1 by omega)
      (by omega : 0 ≤ (3 : ℤ)) (by omega : 0 ≤ v)
    omega
  have hx : 0 ≤ x := by dsimp [x]; omega
  let l := x.toNat
  have hl : (l : ℤ) = x := Int.toNat_of_nonneg hx
  obtain ⟨hL,hR⟩ := equal_gap_bracket hv
  have left : 0 < residual (l : ℤ) (t : ℤ) 1 3 := by
    change 0 < w0 (l : ℤ)+w4 (l : ℤ) (t : ℤ)-w1 (l : ℤ) (t : ℤ)-w3 (l : ℤ) (t : ℤ)
    rw [gap_factor,hl]
    exact hL
  have right : residual ((l+1 : ℕ) : ℤ) (t : ℤ) 1 3 < 0 := by
    change w0 ((l+1 : ℕ) : ℤ)+w4 ((l+1 : ℕ) : ℤ) (t : ℤ)
      -w1 ((l+1 : ℕ) : ℤ) (t : ℤ)-w3 ((l+1 : ℕ) : ℤ) (t : ℤ) < 0
    rw [gap_factor,Int.natCast_add,Int.cast_ofNat_Int,hl]
    exact hR
  exact no_root_of_bracket (a := 1) (b := 3) (by decide) (by decide) (by decide) left right i

/-- The finite Rust replay checks this premise over the complete bounded region. -/
def FiniteCheck : Prop :=
  ∀ i t : ℕ, t ≤ 1000 → 2*i+t+8 < 18*(t+6) →
    residual (i : ℤ) (t : ℤ) 2 3 ≠ 0 ∧ residual (i : ℤ) (t : ℤ) 3 3 ≠ 0

theorem classification (finite : FiniteCheck) {n i a b : ℕ} (hi : i+4 ≤ n/2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < 4) :
    n.choose i+n.choose (i+4) = n.choose (i+a)+n.choose (i+b) ↔
      a=2 ∧ b=2 ∧ n+4=(n-(2*i+4))^2 := by
  let t := n-(2*i+8)
  have hn : n=2*i+t+8 := by dsimp [t]; omega
  have hv : n-(2*i+4)=t+4 := by omega
  rw [collision_iff_residual hn (by omega) (by omega),hv]
  have ht : 0 ≤ (t : ℤ) := by positivity
  have hj : 0 ≤ (i : ℤ) := by positivity
  have hp : 0 < (2*(i : ℤ)+(t : ℤ)+8) := by positivity
  have hcases : (a=1 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=1 ∧ b=3) ∨
      (a=2 ∧ b=2) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=3) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h : 0 < residual (i : ℤ) (t : ℤ) 1 1 := by
      change 0 < w0 (i : ℤ)+w4 (i : ℤ) (t : ℤ)-w1 (i : ℤ) (t : ℤ)-w1 (i : ℤ) (t : ℤ)
      linarith only [right_repeated_pos hj ht]
    simp [h.ne']
  · simp [right_mixed (i := i) (t := t)]
  · simp [equal_outer_gaps (i := i) (t := t)]
  · simp only [true_and]
    have h : residual (i : ℤ) (t : ℤ) 2 2 =
        (((t : ℤ)+4)^2-(2*(i : ℤ)+(t : ℤ)+8)-4)
        *(2*(i : ℤ)+(t : ℤ)+9)*(2*(i : ℤ)+(t : ℤ)+10) := by
      unfold residual weight
      linear_combination midpoint_factor (i : ℤ) (t : ℤ)
    rw [h]
    have h9 : 2*(i : ℤ)+(t : ℤ)+9 ≠ 0 := by positivity
    have h10 : 2*(i : ℤ)+(t : ℤ)+10 ≠ 0 := by positivity
    rw [mul_eq_zero,mul_eq_zero,or_iff_left h10,or_iff_left h9]
    have hn' : (n : ℤ)=2*(i : ℤ)+(t : ℤ)+8 := by exact_mod_cast hn
    rw [← hn']
    constructor
    · intro hz
      exact_mod_cast (show (n : ℤ)+4=((t : ℤ)+4)^2 by linarith)
    · intro hz
      have hz' : (n : ℤ)+4=((t : ℤ)+4)^2 := by exact_mod_cast hz
      linarith
  · have h : residual (i : ℤ) (t : ℤ) 2 3 ≠ 0 := by
      intro hz
      have hf : f412 (2*(i : ℤ)+(t : ℤ)+8) (t : ℤ) = 0 := by
        rw [map412]
        change w0 (i : ℤ)+w4 (i : ℤ) (t : ℤ)-w2 (i : ℤ) (t : ℤ)-w3 (i : ℤ) (t : ℤ) = 0 at hz
        rw [hz,mul_zero]
      by_cases hs : t ≤ 1000
      · exact (finite i t hs (by exact_mod_cast head412 ht hf)).1 hz
      · exact no_large412 hp (by omega) hf
    simp [h]
  · have h : residual (i : ℤ) (t : ℤ) 3 3 ≠ 0 := by
      intro hz
      have hf : f411 (2*(i : ℤ)+(t : ℤ)+8) (t : ℤ) = 0 := by
        rw [map411]
        change w0 (i : ℤ)+w4 (i : ℤ) (t : ℤ)-w3 (i : ℤ) (t : ℤ)-w3 (i : ℤ) (t : ℤ) = 0 at hz
        linarith only [hz]
      by_cases hs : t ≤ 1000
      · exact (finite i t hs (by exact_mod_cast head411 ht hf)).2 hz
      · exact no_large411 hp (by omega) hf
    simp [h]

end PascalSpanFour

#print axioms PascalSpanFour.classification
