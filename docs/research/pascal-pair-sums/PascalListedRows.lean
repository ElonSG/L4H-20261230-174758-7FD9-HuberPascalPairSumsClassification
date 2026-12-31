import Mathlib
import Target

namespace PascalListedRows

private def pairs (h : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range h).product (Finset.range h)).filter fun p => p.1 ≤ p.2

private def lastColumn (h : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (h+1)).image fun i => (i,h)

private theorem pairs_succ (h : ℕ) :
    pairs (h+1) = pairs h ∪ lastColumn h := by
  ext ⟨i,j⟩
  simp [pairs, lastColumn, Finset.mem_image]
  constructor
  · intro ⟨⟨hi,hj⟩,hij⟩
    by_cases he : j = h
    · exact Or.inr ⟨by omega,he.symm⟩
    · exact Or.inl ⟨⟨by omega,by omega⟩,hij⟩
  · rintro (⟨⟨hi,hj⟩,hij⟩ | ⟨hi,hj⟩)
    · exact ⟨⟨by omega,by omega⟩,hij⟩
    · exact ⟨⟨hi,by omega⟩,by omega⟩

private theorem pairs_card (h : ℕ) : (pairs h).card = (h+1).choose 2 := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hd : Disjoint (pairs h) (lastColumn h) := by
      refine Finset.disjoint_left.mpr ?_
      intro ⟨i,j⟩ hp hc
      simp [pairs] at hp
      simp [lastColumn] at hc
      omega
    have hl : (lastColumn h).card = h+1 := by
      unfold lastColumn
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact congrArg Prod.fst hab
    rw [pairs_succ, Finset.card_union_of_disjoint hd, ih, hl]
    simpa only [Nat.choose_one_right, add_comm] using (Nat.choose_succ_succ' (h+1) 1).symm

private def pairSum (n : ℕ) (p : ℕ × ℕ) : ℕ :=
  n.choose p.1 + n.choose p.2

private theorem mem_pairs {h i j : ℕ} :
    (i,j) ∈ pairs (h+1) ↔ i ≤ j ∧ j ≤ h := by
  simp [pairs]
  omega

theorem collision_iff (n : ℕ) :
    pascalPairCount n < (n/2+2).choose 2 ↔
      ∃ i j k l : ℕ, i ≤ j ∧ j ≤ n/2 ∧ k ≤ l ∧ l ≤ n/2 ∧
        (i,j) ≠ (k,l) ∧ n.choose i + n.choose j = n.choose k + n.choose l := by
  change ((pairs (n/2+1)).image (pairSum n)).card < _ ↔ _
  rw [← show (pairs (n/2+1)).card = (n/2+2).choose 2 from pairs_card _]
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, hp, ⟨k,l⟩, hq, hne, he⟩ := Finset.exists_ne_map_eq_of_card_image_lt h
    exact ⟨i,j,k,l,(mem_pairs.mp hp).1,(mem_pairs.mp hp).2,
      (mem_pairs.mp hq).1,(mem_pairs.mp hq).2,hne,he⟩
  · rintro ⟨i,j,k,l,hij,hj,hkl,hl,hne,he⟩
    have hle := Finset.card_image_le (s := pairs (n/2+1)) (f := pairSum n)
    apply lt_of_le_of_ne hle
    intro hEq
    exact hne (Finset.injOn_of_card_image_eq hEq
      (mem_pairs.mpr ⟨hij,hj⟩) (mem_pairs.mpr ⟨hkl,hl⟩) he)

private theorem gapData (d a : ℕ) (hd : 4 ≤ d) (ha : a ≤ 4) :
    let i := (d*(d-1))/2-a
    let n := d^2-a
    n = 2*i+d+a ∧ i+a ≤ n/2 := by
  dsimp
  have hm := Nat.mod_two_eq_zero_or_one d
  have he : d*(d-1) % 2 = 0 := by
    rcases hm with h | h
    · simp [Nat.mul_mod, h]
    · have hh : (d-1)%2=0 := by omega
      simp [Nat.mul_mod, hh]
  have hn : 4 ≤ d*(d-1)/2 := by
    have hmul : 12 ≤ d*(d-1) := by
      exact Nat.mul_le_mul hd (by omega : 3 ≤ d-1)
    omega
  have hsq : d^2 = d*(d-1)+d := by
    have h : d-1+1=d := by omega
    calc
      d^2 = d*d := by ring
      _ = d*(d-1+1) := by rw [h]
      _ = d*(d-1)+d := by ring
  omega

private theorem cleared_two {n i d : ℕ} (h : n = 2*i+d+2) (hn : n+2 = d^2) :
    n.choose i + n.choose (i+2) = 2*n.choose (i+1) := by
  have h0 := Nat.choose_succ_right_eq n i
  have h1 := Nat.choose_succ_right_eq n (i+1)
  have e0 : n-i = i+d+2 := by omega
  have e1 : n-(i+1) = i+d+1 := by omega
  rw [e0] at h0
  rw [e1] at h1
  have he : 2*i+d+4=d^2 := by omega
  have hm : (i+1)*(i+2)+ (i+d+2)*(i+d+1) =
      2*(i+d+2)*(i+2) := by nlinarith
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (i+1)*(i+2))
  calc
    _ = n.choose i * ((i+1)*(i+2)+(i+d+2)*(i+d+1)) := by
      calc
        _ = n.choose i*((i+1)*(i+2))+
            (n.choose (i+2)*(i+2))*(i+1) := by ring
        _ = _ := by rw [h1]; rw [show n.choose (i+1)*(i+d+1)*(i+1) =
              n.choose (i+1)*(i+1)*(i+d+1) by ring,h0]; ring
    _ = _ := by rw [hm]; rw [show n.choose i * (2*(i+d+2)*(i+2)) =
        2*(n.choose i*(i+d+2))*(i+2) by ring, ← h0]; ring

private theorem weighted_step {n k N D Q r : ℕ} (hk : n-k=r)
    (h : n.choose k * D = N * Q) :
    n.choose (k+1) * (D*(k+1)) = N*(Q*r) := by
  calc
    _ = (n.choose (k+1)*(k+1))*D := by ring
    _ = (n.choose k*r)*D := by rw [Nat.choose_succ_right_eq, hk]
    _ = (n.choose k*D)*r := by ring
    _ = _ := by rw [h]; ring

private theorem cleared_three {n i d : ℕ} (h : n = 2*i+d+3) (hn : n+3 = d^2) :
    n.choose i + n.choose (i+3) = n.choose (i+1)+n.choose (i+2) := by
  let p := (i+1)*(i+2)*(i+3)
  have h1 : n.choose (i+1)*(i+1)=n.choose i*(i+d+3) := by
    rw [Nat.choose_succ_right_eq, show n-i=i+d+3 by omega]
  have h2 := weighted_step (k := i+1) (show n-(i+1)=i+d+2 by omega) h1
  have h3 := weighted_step (k := i+2) (show n-(i+2)=i+d+1 by omega) h2
  have he : d^2=2*i+d+6 := by omega
  have he' := congrArg (fun t : ℕ => t*(2*i+d+4)) he
  have hm : p+(i+d+3)*(i+d+2)*(i+d+1) =
      (i+d+3)*(i+2)*(i+3)+(i+d+3)*(i+d+2)*(i+3) := by
    dsimp [p]
    nlinarith only [he']
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p by dsimp [p]; positivity)
  calc
    _ = n.choose i * (p+(i+d+3)*(i+d+2)*(i+d+1)) := by
      rw [Nat.add_mul]
      change n.choose i * p + n.choose (i+2+1) * ((i+1)*(i+1+1)*(i+2+1)) = _
      rw [h3]
      ring
    _ = n.choose i * ((i+d+3)*(i+2)*(i+3)+(i+d+3)*(i+d+2)*(i+3)) := by rw [hm]
    _ = _ := by
      simp only [p, Nat.add_mul]
      calc
        _ = (n.choose i*(i+d+3))*(i+2)*(i+3)+
            (n.choose i*((i+d+3)*(i+d+2)))*(i+3) := by ring
        _ = _ := by rw [←h1, ←h2]; ring

private theorem cleared_four {n i d : ℕ} (h : n = 2*i+d+4) (hn : n+4 = d^2) :
    n.choose i + n.choose (i+4) = 2*n.choose (i+2) := by
  let p := (i+1)*(i+2)*(i+3)*(i+4)
  have h1 : n.choose (i+1)*(i+1)=n.choose i*(i+d+4) := by
    rw [Nat.choose_succ_right_eq, show n-i=i+d+4 by omega]
  have h2 := weighted_step (k := i+1) (show n-(i+1)=i+d+3 by omega) h1
  have h3 := weighted_step (k := i+2) (show n-(i+2)=i+d+2 by omega) h2
  have h4 := weighted_step (k := i+3) (show n-(i+3)=i+d+1 by omega) h3
  have he : d^2=2*i+d+8 := by omega
  have he' := congrArg (fun t : ℕ => t*(2*i+d+5)*(2*i+d+6)) he
  have hm : p+(i+d+4)*(i+d+3)*(i+d+2)*(i+d+1) =
      2*((i+d+4)*(i+d+3))*(i+3)*(i+4) := by
    dsimp [p]
    nlinarith only [he']
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p by dsimp [p]; positivity)
  calc
    _ = n.choose i * (p+(i+d+4)*(i+d+3)*(i+d+2)*(i+d+1)) := by
      rw [Nat.add_mul]
      change n.choose i * p + n.choose (i+3+1) *
        ((i+1)*(i+1+1)*(i+2+1)*(i+3+1)) = _
      rw [h4]
      ring
    _ = n.choose i * (2*((i+d+4)*(i+d+3))*(i+3)*(i+4)) := by rw [hm]
    _ = _ := by
      calc
        _ = 2*(n.choose i*((i+d+4)*(i+d+3)))*(i+3)*(i+4) := by ring
        _ = _ := by rw [←h2]; dsimp [p]; ring

theorem listed_rows {n : ℕ} (h : huberRows n) :
    pascalPairCount n < (n/2+2).choose 2 := by
  rw [collision_iff]
  unfold huberRows at h
  rcases h with rfl | rfl | rfl | rfl | ⟨d,hd,h4|h3|h2⟩
  · exact ⟨0,3,1,2,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,3,2,2,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨4,7,6,6,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨16,21,19,20,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · let i := d*(d-1)/2-4
    have hx := gapData d 4 hd le_rfl
    change d^2-4 = 2*i+d+4 ∧ i+4 ≤ (d^2-4)/2 at hx
    have hn : n=d^2-4 := by omega
    have he := cleared_four (by omega : n=2*i+d+4) h4
    exact ⟨i,i+4,i+2,i+2,by omega,by omega,le_rfl,by omega,
      by intro hp; have := congrArg Prod.fst hp; omega, by rw [he,two_mul]⟩
  · let i := d*(d-1)/2-3
    have hx := gapData d 3 hd (by decide)
    change d^2-3 = 2*i+d+3 ∧ i+3 ≤ (d^2-3)/2 at hx
    have hn : n=d^2-3 := by omega
    have he := cleared_three (by omega : n=2*i+d+3) h3
    exact ⟨i,i+3,i+1,i+2,by omega,by omega,by omega,by omega,
      by intro hp; have := congrArg Prod.fst hp; omega,he⟩
  · let i := d*(d-1)/2-2
    have hx := gapData d 2 hd (by decide)
    change d^2-2 = 2*i+d+2 ∧ i+2 ≤ (d^2-2)/2 at hx
    have hn : n=d^2-2 := by omega
    have he := cleared_two (by omega : n=2*i+d+2) h2
    exact ⟨i,i+2,i+1,i+1,by omega,by omega,le_rfl,by omega,
      by intro hp; have := congrArg Prod.fst hp; omega, by rw [he,two_mul]⟩

#print axioms collision_iff
#print axioms listed_rows

end PascalListedRows
