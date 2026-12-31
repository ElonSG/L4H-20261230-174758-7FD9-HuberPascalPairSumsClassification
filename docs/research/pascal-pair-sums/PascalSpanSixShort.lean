/- SPDX-License-Identifier: Apache-2.0 OR CC-BY-4.0 -/
import PascalClearedResidual

namespace PascalSpanSixShort

open PascalClearedResidual (weight no_root_of_bracket)
local notation "F" => PascalClearedResidual.residual 6

private theorem expand_weights (i t : ℤ) :
    let x := i+t+12
    weight 6 i t 0 = (i+1)*(i+2)*(i+3)*(i+4)*(i+5)*(i+6) ∧
    weight 6 i t 1 = x*(i+2)*(i+3)*(i+4)*(i+5)*(i+6) ∧
    weight 6 i t 2 = x*(x-1)*(i+3)*(i+4)*(i+5)*(i+6) ∧
    weight 6 i t 3 = x*(x-1)*(x-2)*(i+4)*(i+5)*(i+6) ∧
    weight 6 i t 4 = x*(x-1)*(x-2)*(x-3)*(i+5)*(i+6) ∧
    weight 6 i t 5 = x*(x-1)*(x-2)*(x-3)*(x-4)*(i+6) ∧
    weight 6 i t 6 = x*(x-1)*(x-2)*(x-3)*(x-4)*(x-5) := by
  dsimp only [weight]
  norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top]
  ring_nf
  simp

private theorem positive11 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 < F i j 1 1 := by
  obtain ⟨h0,h1,_,_,_,_,h6⟩ := expand_weights i j
  simp only [PascalClearedResidual.residual,h0,h1,h6]
  ring_nf
  positivity

private theorem right11 (i t : ℕ) :
    F (i : ℤ) (t : ℤ) 1 1 ≠ 0 := by
  exact (positive11 (by positivity) (by positivity)).ne'

private theorem positive12 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 < F i j 1 2 := by
  obtain ⟨h0,h1,h2,_,_,_,h6⟩ := expand_weights i j
  simp only [PascalClearedResidual.residual,h0,h1,h2,h6]
  ring_nf
  positivity

private theorem right12 (i t : ℕ) :
    F (i : ℤ) (t : ℤ) 1 2 ≠ 0 := by
  exact (positive12 (by positivity) (by positivity)).ne'

private theorem positive13 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 < F i (j+1) 1 3 := by
  obtain ⟨h0,h1,_,h3,_,_,h6⟩ := expand_weights i (j+1)
  simp only [PascalClearedResidual.residual,h0,h1,h3,h6]
  ring_nf
  positivity

private theorem right13 (i t : ℕ) :
    F (i : ℤ) (t : ℤ) 1 3 ≠ 0 := by
  by_cases ht : t < 1
  · interval_cases t
    · exact no_root_of_bracket (a := 1) (b := 3) (l := 122)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, t=j+1 := ⟨t-1,by omega⟩
    push_cast
    exact (positive13 (by positivity) (by positivity)).ne'

private theorem positive14 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 < F i (j+7) 1 4 := by
  obtain ⟨h0,h1,_,_,h4,_,h6⟩ := expand_weights i (j+7)
  simp only [PascalClearedResidual.residual,h0,h1,h4,h6]
  ring_nf
  positivity

private theorem right14 (i t : ℕ) :
    F (i : ℤ) (t : ℤ) 1 4 ≠ 0 := by
  by_cases ht : t < 7
  · interval_cases t
    · exact no_root_of_bracket (a := 1) (b := 4) (l := 21)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 4) (l := 40)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 4) (l := 69)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 4) (l := 116)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 4) (l := 199)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 4) (l := 372)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 4) (l := 905)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, t=j+7 := ⟨t-7,by omega⟩
    push_cast
    exact (positive14 (by positivity) (by positivity)).ne'

private theorem positive22 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 < F i (j+2) 2 2 := by
  obtain ⟨h0,_,h2,_,_,_,h6⟩ := expand_weights i (j+2)
  simp only [PascalClearedResidual.residual,h0,h2,h6]
  ring_nf
  positivity

private theorem right22 (i t : ℕ) :
    F (i : ℤ) (t : ℤ) 2 2 ≠ 0 := by
  by_cases ht : t < 2
  · interval_cases t
    · exact no_root_of_bracket (a := 2) (b := 2) (l := 73)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 2) (l := 212)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, t=j+2 := ⟨t-2,by omega⟩
    push_cast
    exact (positive22 (by positivity) (by positivity)).ne'

private theorem positive23 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 < F i (j+11) 2 3 := by
  obtain ⟨h0,_,h2,h3,_,_,h6⟩ := expand_weights i (j+11)
  simp only [PascalClearedResidual.residual,h0,h2,h3,h6]
  ring_nf
  positivity

private theorem right23 (i t : ℕ) :
    F (i : ℤ) (t : ℤ) 2 3 ≠ 0 := by
  by_cases ht : t < 11
  · interval_cases t
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 19)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 33)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 52)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 78)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 114)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 165)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 240)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 357)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 557)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 968)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 2219)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, t=j+11 := ⟨t-11,by omega⟩
    push_cast
    exact (positive23 (by positivity) (by positivity)).ne'

private theorem bracket15even (u : ℕ) :
    let l : ℕ := 2*(u+1)^2+11*(u+1)+6
    0 < F (l : ℤ) (↑((2*(u+1)) : ℕ) : ℤ) 1 5 ∧
      F ((l+1 : ℕ) : ℤ) (↑((2*(u+1)) : ℕ) : ℤ) 1 5 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual,(expand_weights _ _).1,
    (expand_weights _ _).2.1,(expand_weights _ _).2.2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem bracket15odd (u : ℕ) :
    let l : ℕ := 2*u^2+13*u+12
    0 < F (l : ℤ) (↑((2*u+1) : ℕ) : ℤ) 1 5 ∧
      F ((l+1 : ℕ) : ℤ) (↑((2*u+1) : ℕ) : ℤ) 1 5 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual,(expand_weights _ _).1,
    (expand_weights _ _).2.1,(expand_weights _ _).2.2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem balanced15 (i t : ℕ) : F (i : ℤ) (t : ℤ) 1 5 ≠ 0 := by
  rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with he | ho
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact no_root_of_bracket (l := 5) (by decide) (by decide) (by decide) (by decide) (by decide) i
    · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*(u+1) := ⟨t/2-1,by omega⟩
      exact no_root_of_bracket (by decide) (by decide) (by decide)
        (bracket15even u).1 (bracket15even u).2 i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u+1 := ⟨t/2,by omega⟩
    exact no_root_of_bracket (by decide) (by decide) (by decide)
      (bracket15odd u).1 (bracket15odd u).2 i

private theorem bracket24even (u : ℕ) :
    let l : ℕ := 2*u^2+11*u+7
    0 < F (l : ℤ) (↑((2*u) : ℕ) : ℤ) 2 4 ∧
      F ((l+1 : ℕ) : ℤ) (↑((2*u) : ℕ) : ℤ) 2 4 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual,(expand_weights _ _).1,
    (expand_weights _ _).2.2.1,(expand_weights _ _).2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem bracket24odd (u : ℕ) :
    let l : ℕ := 2*u^2+13*u+13
    0 < F (l : ℤ) (↑((2*u+1) : ℕ) : ℤ) 2 4 ∧
      F ((l+1 : ℕ) : ℤ) (↑((2*u+1) : ℕ) : ℤ) 2 4 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual,(expand_weights _ _).1,
    (expand_weights _ _).2.2.1,(expand_weights _ _).2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem balanced24 (i t : ℕ) : F (i : ℤ) (t : ℤ) 2 4 ≠ 0 := by
  rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with he | ho
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u := ⟨t/2,by omega⟩
    exact no_root_of_bracket (by decide) (by decide) (by decide)
      (bracket24even u).1 (bracket24even u).2 i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u+1 := ⟨t/2,by omega⟩
    exact no_root_of_bracket (by decide) (by decide) (by decide)
      (bracket24odd u).1 (bracket24odd u).2 i

private theorem bracket33even (u : ℕ) :
    let l : ℕ := 2*u^2+11*u+8
    0 < F (l : ℤ) (↑((2*u) : ℕ) : ℤ) 3 3 ∧
      F ((l+1 : ℕ) : ℤ) (↑((2*u) : ℕ) : ℤ) 3 3 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual,(expand_weights _ _).1,
    (expand_weights _ _).2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem bracket33odd (u : ℕ) :
    let l : ℕ := 2*u^2+13*u+14
    0 < F (l : ℤ) (↑((2*u+1) : ℕ) : ℤ) 3 3 ∧
      F ((l+1 : ℕ) : ℤ) (↑((2*u+1) : ℕ) : ℤ) 3 3 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual,(expand_weights _ _).1,
    (expand_weights _ _).2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem balanced33 (i t : ℕ) : F (i : ℤ) (t : ℤ) 3 3 ≠ 0 := by
  rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with he | ho
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u := ⟨t/2,by omega⟩
    exact no_root_of_bracket (by decide) (by decide) (by decide)
      (bracket33even u).1 (bracket33even u).2 i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u+1 := ⟨t/2,by omega⟩
    exact no_root_of_bracket (by decide) (by decide) (by decide)
      (bracket33odd u).1 (bracket33odd u).2 i

theorem no_root (i t : ℕ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < 6) (hs : a+b ≤ 6) :
    F (i : ℤ) (t : ℤ) a b ≠ 0 := by
  have ha6 : a < 6 := by omega
  interval_cases a <;> interval_cases b <;> try omega
  · exact right11 i t
  · exact right12 i t
  · exact right13 i t
  · exact right14 i t
  · exact balanced15 i t
  · exact right22 i t
  · exact right23 i t
  · exact balanced24 i t
  · exact balanced33 i t

end PascalSpanSixShort

#print axioms PascalSpanSixShort.no_root
