/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalClearedResidual

namespace PascalSpanFiveShort
open PascalClearedResidual

theorem expand_weights (i t : ℤ) :
    let x := i+t+10
    weight 5 i t 0 = (i+1)*(i+2)*(i+3)*(i+4)*(i+5) ∧
    weight 5 i t 1 = x*(i+2)*(i+3)*(i+4)*(i+5) ∧
    weight 5 i t 2 = x*(x-1)*(i+3)*(i+4)*(i+5) ∧
    weight 5 i t 3 = x*(x-1)*(x-2)*(i+4)*(i+5) ∧
    weight 5 i t 4 = x*(x-1)*(x-2)*(x-3)*(i+5) ∧
    weight 5 i t 5 = x*(x-1)*(x-2)*(x-3)*(x-4) := by
  dsimp only [weight]
  norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top]
  ring_nf
  simp

private theorem right11 {i t : ℤ} (hi : 0 ≤ i) (ht : 0 ≤ t) :
    0 < PascalClearedResidual.residual 5 i t 1 1 := by
  obtain ⟨h0,h1,_,_,_,h5⟩ := expand_weights i t
  unfold PascalClearedResidual.residual
  rw [h0,h1,h5]
  ring_nf
  positivity

private theorem right12 {i t : ℤ} (hi : 0 ≤ i) (ht : 0 ≤ t) :
    0 < PascalClearedResidual.residual 5 i t 1 2 := by
  obtain ⟨h0,h1,h2,_,_,h5⟩ := expand_weights i t
  unfold PascalClearedResidual.residual
  rw [h0,h1,h2,h5]
  ring_nf
  positivity

private theorem right13 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 < PascalClearedResidual.residual 5 i (j+5) 1 3 := by
  obtain ⟨h0,h1,_,h3,_,h5⟩ := expand_weights i (j+5)
  unfold PascalClearedResidual.residual
  rw [h0,h1,h3,h5]
  ring_nf
  positivity

private theorem right22 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 < PascalClearedResidual.residual 5 i (j+7) 2 2 := by
  obtain ⟨h0,_,h2,_,_,h5⟩ := expand_weights i (j+7)
  unfold PascalClearedResidual.residual
  rw [h0,h2,h5]
  ring_nf
  positivity

theorem right13_no_root (i t : ℕ) :
    PascalClearedResidual.residual 5 (i : ℤ) (t : ℤ) 1 3 ≠ 0 := by
  by_cases ht : t < 5
  · interval_cases t
    · exact no_root_of_bracket (a := 1) (b := 3) (l := 16)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 3) (l := 36)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 3) (l := 73)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 3) (l := 151)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 3) (l := 398)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = j+5 := ⟨t-5,by omega⟩
    push_cast
    exact (right13 (by positivity) (by positivity)).ne'

theorem right22_no_root (i t : ℕ) :
    PascalClearedResidual.residual 5 (i : ℤ) (t : ℤ) 2 2 ≠ 0 := by
  by_cases ht : t < 7
  · interval_cases t
    · exact no_root_of_bracket (a := 2) (b := 2) (l := 15)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 2) (l := 30)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 2) (l := 53)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 2) (l := 92)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 2) (l := 160)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 2) (l := 303)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 2) (l := 747)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = j+7 := ⟨t-7,by omega⟩
    push_cast
    exact (right22 (by positivity) (by positivity)).ne'

private theorem even_bracket (u : ℕ) (a : ℕ) (ha : a = 1 ∨ a = 2) :
    let k : ℕ := 2*u^2+9*u+2+a
    0 < PascalClearedResidual.residual 5 (k : ℤ) (↑(2*u : ℕ) : ℤ) a (5-a) ∧
      PascalClearedResidual.residual 5 ((k+1 : ℕ) : ℤ) (↑(2*u : ℕ) : ℤ) a (5-a) < 0 := by
  rcases ha with rfl | rfl
  all_goals
    dsimp only
    push_cast
    unfold PascalClearedResidual.residual
    simp only [(expand_weights _ _).1,(expand_weights _ _).2.1,(expand_weights _ _).2.2.1,
      (expand_weights _ _).2.2.2.1,(expand_weights _ _).2.2.2.2.1,(expand_weights _ _).2.2.2.2.2]
    constructor
    · ring_nf
      positivity
    · rw [← neg_pos]
      ring_nf
      positivity

private theorem odd_bracket (u : ℕ) (a : ℕ) (ha : a = 1 ∨ a = 2) :
    let k : ℕ := 2*u^2+11*u+7+a
    0 < PascalClearedResidual.residual 5 (k : ℤ) (↑(2*u+1 : ℕ) : ℤ) a (5-a) ∧
      PascalClearedResidual.residual 5 ((k+1 : ℕ) : ℤ) (↑(2*u+1 : ℕ) : ℤ) a (5-a) < 0 := by
  rcases ha with rfl | rfl
  all_goals
    dsimp only
    push_cast
    unfold PascalClearedResidual.residual
    simp only [(expand_weights _ _).1,(expand_weights _ _).2.1,(expand_weights _ _).2.2.1,
      (expand_weights _ _).2.2.2.1,(expand_weights _ _).2.2.2.2.1,(expand_weights _ _).2.2.2.2.2]
    constructor
    · ring_nf
      positivity
    · rw [← neg_pos]
      ring_nf
      positivity

theorem balanced_no_root (i t a : ℕ) (ha : a = 1 ∨ a = 2) :
    PascalClearedResidual.residual 5 (i : ℤ) (t : ℤ) a (5-a) ≠ 0 := by
  have hpos : 0 < a := by omega
  have horder : a ≤ 5-a := by omega
  have hspan : 5-a < 5 := by omega
  rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with ht | ht
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u := ⟨t/2,by omega⟩
    exact no_root_of_bracket hpos horder hspan
      (even_bracket u a ha).1 (even_bracket u a ha).2 i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u+1 := ⟨t/2,by omega⟩
    exact no_root_of_bracket hpos horder hspan
      (odd_bracket u a ha).1 (odd_bracket u a ha).2 i

theorem short_no_root (i t : ℕ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < 5) (hs : a+b ≤ 5) :
    PascalClearedResidual.residual 5 (i : ℤ) (t : ℤ) a b ≠ 0 := by
  have ha5 : a < 5 := by omega
  interval_cases a <;> interval_cases b <;> try omega
  · exact (right11 (by positivity) (by positivity)).ne'
  · exact (right12 (by positivity) (by positivity)).ne'
  · exact right13_no_root i t
  · exact balanced_no_root i t 1 (Or.inl rfl)
  · exact right22_no_root i t
  · exact balanced_no_root i t 2 (Or.inr rfl)

end PascalSpanFiveShort
