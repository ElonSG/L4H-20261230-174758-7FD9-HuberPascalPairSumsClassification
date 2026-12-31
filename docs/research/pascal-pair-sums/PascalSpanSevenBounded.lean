import PascalSpanSevenShort
import PascalSpanSevenSmall

namespace PascalSpanSevenBounded

/-- For outer indices at distance seven on the folded half-row, no inner pair
collides within one thousand of the centre. The twelve shapes with
`a + b ≤ 7` have no collision anywhere on the folded half-row. -/
theorem no_collision {n i a b : ℕ} (hi : i+7 ≤ n/2) (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b < 7) (hscope : n ≤ 2*i+14+1000 ∨ a+b ≤ 7) :
    n.choose i+n.choose (i+7) ≠ n.choose (i+a)+n.choose (i+b) := by
  rcases hscope with hoff | hshort
  · by_cases hs : a+b ≤ 7
    · exact PascalSpanSevenShort.no_collision hi ha hab hb hs
    · obtain ⟨t,row⟩ : ∃ t : ℕ, n=2*i+t+2*7 := ⟨n-2*i-14,by omega⟩
      have ht : t ≤ 1000 := by omega
      intro hc
      have hz := (PascalClearedResidual.collision_iff row (by omega : a ≤ 7)
        (by omega : b ≤ 7)).mp hc
      have ha7 : a < 7 := by omega
      interval_cases a <;> interval_cases b <;> try omega
      · exact PascalSpanSevenSmall.small26 ht hz
      · exact PascalSpanSevenSmall.small35 ht hz
      · exact PascalSpanSevenSmall.small36 ht hz
      · exact PascalSpanSevenSmall.small44 ht hz
      · exact PascalSpanSevenSmall.small45 ht hz
      · exact PascalSpanSevenSmall.small46 ht hz
      · exact PascalSpanSevenSmall.small55 ht hz
      · exact PascalSpanSevenSmall.small56 ht hz
      · exact PascalSpanSevenSmall.small66 ht hz
  · exact PascalSpanSevenShort.no_collision hi ha hab hb hshort

end PascalSpanSevenBounded

#print axioms PascalSpanSevenBounded.no_collision
