import PascalClearedResidual

namespace PascalSpanSevenShort

open PascalClearedResidual (weight no_root_of_bracket)
local notation "F" => PascalClearedResidual.residual 7

private theorem expand_weights (i t : ℤ) :
    let x := i+t+14
    weight 7 i t 0 = (i+1)*(i+2)*(i+3)*(i+4)*(i+5)*(i+6)*(i+7) ∧
    weight 7 i t 1 = x*(i+2)*(i+3)*(i+4)*(i+5)*(i+6)*(i+7) ∧
    weight 7 i t 2 = x*(x-1)*(i+3)*(i+4)*(i+5)*(i+6)*(i+7) ∧
    weight 7 i t 3 = x*(x-1)*(x-2)*(i+4)*(i+5)*(i+6)*(i+7) ∧
    weight 7 i t 4 = x*(x-1)*(x-2)*(x-3)*(i+5)*(i+6)*(i+7) ∧
    weight 7 i t 5 = x*(x-1)*(x-2)*(x-3)*(x-4)*(i+6)*(i+7) ∧
    weight 7 i t 6 = x*(x-1)*(x-2)*(x-3)*(x-4)*(x-5)*(i+7) ∧
    weight 7 i t 7 = x*(x-1)*(x-2)*(x-3)*(x-4)*(x-5)*(x-6) := by
  dsimp only [weight]
  norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top]
  ring_nf
  simp

private theorem positive11 {i u : ℤ} (hi : 0 ≤ i) (hu : 0 ≤ u) :
    0 < F i u 1 1 := by
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  ring_nf
  positivity

private theorem right11 (i t : ℕ) : F (i : ℤ) (t : ℤ) 1 1 ≠ 0 := by
  exact (positive11 (by positivity) (by positivity)).ne'

private theorem positive12 {i u : ℤ} (hi : 0 ≤ i) (hu : 0 ≤ u) :
    0 < F i u 1 2 := by
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.1, (expand_weights _ _).2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  ring_nf
  positivity

private theorem right12 (i t : ℕ) : F (i : ℤ) (t : ℤ) 1 2 ≠ 0 := by
  exact (positive12 (by positivity) (by positivity)).ne'

private theorem positive13 {i u : ℤ} (hi : 0 ≤ i) (hu : 0 ≤ u) :
    0 < F i u 1 3 := by
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.1, (expand_weights _ _).2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  ring_nf
  positivity

private theorem right13 (i t : ℕ) : F (i : ℤ) (t : ℤ) 1 3 ≠ 0 := by
  exact (positive13 (by positivity) (by positivity)).ne'

private theorem positive14 {i u : ℤ} (hi : 0 ≤ i) (hu : 0 ≤ u) :
    0 < F i (u+2) 1 4 := by
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.1, (expand_weights _ _).2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  ring_nf
  positivity

private theorem right14 (i t : ℕ) : F (i : ℤ) (t : ℤ) 1 4 ≠ 0 := by
  by_cases ht : t < 2
  · interval_cases t
    · exact no_root_of_bracket (a := 1) (b := 4) (l := 95)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 4) (l := 270)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=u+2 := ⟨t-2,by omega⟩
    push_cast
    exact (positive14 (by positivity) (by positivity)).ne'

private theorem positive15 {i u : ℤ} (hi : 0 ≤ i) (hu : 0 ≤ u) :
    0 < F i (u+9) 1 5 := by
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.1, (expand_weights _ _).2.2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  ring_nf
  positivity

private theorem right15 (i t : ℕ) : F (i : ℤ) (t : ℤ) 1 5 ≠ 0 := by
  by_cases ht : t < 9
  · interval_cases t
    · exact no_root_of_bracket (a := 1) (b := 5) (l := 26)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 5) (l := 45)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 5) (l := 73)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 5) (l := 111)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 5) (l := 169)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 5) (l := 260)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 5) (l := 416)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 5) (l := 738)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 5) (l := 1720)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=u+9 := ⟨t-9,by omega⟩
    push_cast
    exact (positive15 (by positivity) (by positivity)).ne'

private theorem positive22 {i u : ℤ} (hi : 0 ≤ i) (hu : 0 ≤ u) :
    0 < F i u 2 2 := by
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  ring_nf
  positivity

private theorem right22 (i t : ℕ) : F (i : ℤ) (t : ℤ) 2 2 ≠ 0 := by
  exact (positive22 (by positivity) (by positivity)).ne'

private theorem positive23 {i u : ℤ} (hi : 0 ≤ i) (hu : 0 ≤ u) :
    0 < F i (u+4) 2 3 := by
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.2.1, (expand_weights _ _).2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  ring_nf
  positivity

private theorem right23 (i t : ℕ) : F (i : ℤ) (t : ℤ) 2 3 ≠ 0 := by
  by_cases ht : t < 4
  · interval_cases t
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 63)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 117)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 231)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 3) (l := 584)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=u+4 := ⟨t-4,by omega⟩
    push_cast
    exact (positive23 (by positivity) (by positivity)).ne'

private theorem positive24 {i u : ℤ} (hi : 0 ≤ i) (hu : 0 ≤ u) :
    0 < F i (u+15) 2 4 := by
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.2.1, (expand_weights _ _).2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  ring_nf
  positivity

private theorem right24 (i t : ℕ) : F (i : ℤ) (t : ℤ) 2 4 ≠ 0 := by
  by_cases ht : t < 15
  · interval_cases t
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 24)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 39)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 57)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 80)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 109)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 147)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 195)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 259)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 343)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 461)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 629)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 887)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 1326)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 2214)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 2) (b := 4) (l := 4903)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=u+15 := ⟨t-15,by omega⟩
    push_cast
    exact (positive24 (by positivity) (by positivity)).ne'

private theorem positive33 {i u : ℤ} (hi : 0 ≤ i) (hu : 0 ≤ u) :
    0 < F i (u+17) 3 3 := by
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  ring_nf
  positivity

private theorem right33 (i t : ℕ) : F (i : ℤ) (t : ℤ) 3 3 ≠ 0 := by
  by_cases ht : t < 17
  · interval_cases t
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 24)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 38)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 54)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 75)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 102)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 134)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 175)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 227)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 292)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 378)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 491)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 647)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 869)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 1210)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 1785)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 2948)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 3) (b := 3) (l := 6464)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=u+17 := ⟨t-17,by omega⟩
    push_cast
    exact (positive33 (by positivity) (by positivity)).ne'

private theorem bracket16_0 (u : ℕ) :
    let v : ℕ := u+2
    let l : ℕ := 2*v^2+13*v+10
    0 < F (l : ℤ) ((↑(2*v+0 : ℕ)) : ℤ) 1 6 ∧
      F ((l+1 : ℕ) : ℤ) ((↑(2*v+0 : ℕ)) : ℤ) 1 6 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.1, (expand_weights _ _).2.2.2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem bracket16_1 (u : ℕ) :
    let v : ℕ := u+1
    let l : ℕ := 2*v^2+15*v+17
    0 < F (l : ℤ) ((↑(2*v+1 : ℕ)) : ℤ) 1 6 ∧
      F ((l+1 : ℕ) : ℤ) ((↑(2*v+1 : ℕ)) : ℤ) 1 6 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.1, (expand_weights _ _).2.2.2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem bracket25_0 (u : ℕ) :
    let v : ℕ := u
    let l : ℕ := 2*v^2+13*v+11
    0 < F (l : ℤ) ((↑(2*v+0 : ℕ)) : ℤ) 2 5 ∧
      F ((l+1 : ℕ) : ℤ) ((↑(2*v+0 : ℕ)) : ℤ) 2 5 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.2.1, (expand_weights _ _).2.2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem bracket25_1 (u : ℕ) :
    let v : ℕ := u
    let l : ℕ := 2*v^2+15*v+18
    0 < F (l : ℤ) ((↑(2*v+1 : ℕ)) : ℤ) 2 5 ∧
      F ((l+1 : ℕ) : ℤ) ((↑(2*v+1 : ℕ)) : ℤ) 2 5 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.2.1, (expand_weights _ _).2.2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem bracket34_0 (u : ℕ) :
    let v : ℕ := u
    let l : ℕ := 2*v^2+13*v+12
    0 < F (l : ℤ) ((↑(2*v+0 : ℕ)) : ℤ) 3 4 ∧
      F ((l+1 : ℕ) : ℤ) ((↑(2*v+0 : ℕ)) : ℤ) 3 4 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.2.2.1, (expand_weights _ _).2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem bracket34_1 (u : ℕ) :
    let v : ℕ := u
    let l : ℕ := 2*v^2+15*v+19
    0 < F (l : ℤ) ((↑(2*v+1 : ℕ)) : ℤ) 3 4 ∧
      F ((l+1 : ℕ) : ℤ) ((↑(2*v+1 : ℕ)) : ℤ) 3 4 < 0 := by
  dsimp only
  push_cast
  simp only [PascalClearedResidual.residual, (expand_weights _ _).1,
    (expand_weights _ _).2.2.2.1, (expand_weights _ _).2.2.2.2.1,
    (expand_weights _ _).2.2.2.2.2.2.2]
  constructor
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity

private theorem right16 (i t : ℕ) : F (i : ℤ) (t : ℤ) 1 6 ≠ 0 := by
  by_cases ht : t < 3
  · interval_cases t
    · exact no_root_of_bracket (a := 1) (b := 6) (l := 8)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 6) (l := 16)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
    · exact no_root_of_bracket (a := 1) (b := 6) (l := 24)
        (by decide) (by decide) (by decide) (by decide) (by decide) i
  · by_cases h : t % 2 = 0
    · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*(u+2)+0 := ⟨t/2-2, by omega⟩
      exact no_root_of_bracket (by decide) (by decide) (by decide)
        (bracket16_0 u).1 (bracket16_0 u).2 i
    · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*(u+1)+1 := ⟨t/2-1, by omega⟩
      exact no_root_of_bracket (by decide) (by decide) (by decide)
        (bracket16_1 u).1 (bracket16_1 u).2 i

private theorem right25 (i t : ℕ) : F (i : ℤ) (t : ℤ) 2 5 ≠ 0 := by
  by_cases h : t % 2 = 0
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u+0 := ⟨t/2, by omega⟩
    exact no_root_of_bracket (by decide) (by decide) (by decide)
      (bracket25_0 u).1 (bracket25_0 u).2 i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u+1 := ⟨t/2, by omega⟩
    exact no_root_of_bracket (by decide) (by decide) (by decide)
      (bracket25_1 u).1 (bracket25_1 u).2 i

private theorem right34 (i t : ℕ) : F (i : ℤ) (t : ℤ) 3 4 ≠ 0 := by
  by_cases h : t % 2 = 0
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u+0 := ⟨t/2, by omega⟩
    exact no_root_of_bracket (by decide) (by decide) (by decide)
      (bracket34_0 u).1 (bracket34_0 u).2 i
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=2*u+1 := ⟨t/2, by omega⟩
    exact no_root_of_bracket (by decide) (by decide) (by decide)
      (bracket34_1 u).1 (bracket34_1 u).2 i

theorem no_root (i t : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < 7)
    (hs : a+b ≤ 7) : F (i : ℤ) (t : ℤ) a b ≠ 0 := by
  have ha7 : a < 7 := by omega
  interval_cases a <;> interval_cases b <;> try omega
  · exact right11 i t
  · exact right12 i t
  · exact right13 i t
  · exact right14 i t
  · exact right15 i t
  · exact right16 i t
  · exact right22 i t
  · exact right23 i t
  · exact right24 i t
  · exact right25 i t
  · exact right33 i t
  · exact right34 i t

end PascalSpanSevenShort

#print axioms PascalSpanSevenShort.no_root

namespace PascalSpanSevenShort

theorem no_collision {n i a b : ℕ} (hi : i+7 ≤ n/2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < 7) (hs : a+b ≤ 7) :
    n.choose i+n.choose (i+7) ≠ n.choose (i+a)+n.choose (i+b) := by
  obtain ⟨t,row⟩ : ∃ t : ℕ, n=2*i+t+2*7 := ⟨n-2*i-14,by omega⟩
  intro hc
  have hz := (PascalClearedResidual.collision_iff row (by omega : a ≤ 7)
    (by omega : b ≤ 7)).mp hc
  exact no_root i t ha hab hb hs hz

end PascalSpanSevenShort

#print axioms PascalSpanSevenShort.no_collision
