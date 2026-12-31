import Mathlib

namespace PascalWeightedDrop

open scoped BigOperators

private theorem suffix_weight (v : ℝ) (j k : ℕ) :
    ∑ t ∈ Finset.range k, (v+(k : ℝ)-j-2*t-1) = (k : ℝ)*(v-j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : ∑ t ∈ Finset.range k, (v+((k : ℝ)+1)-j-2*t-1) =
        (∑ t ∈ Finset.range k, (v+(k : ℝ)-j-2*t-1)) + k := by
      calc
        _ = ∑ t ∈ Finset.range k, ((v+(k : ℝ)-j-2*t-1)+1) :=
          Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [h, ih]
    ring

theorem suffix_drop {i v : ℝ} {j k : ℕ} {z : ℕ → ℝ}
    (hv : (j : ℝ)+k+1 ≤ v)
    (hmono : ∀ t < k, z (j+t) ≤ z (j+t+1))
    (hmax : ∀ t < k, z (j+t+1) ≤ z (j+k))
    (hrec : ∀ t < k, z (j+t+1)*(i+j+t+2) =
      z (j+t)*(i+v+k+1-t)) :
    (i+v+2)*(z (j+k)-z j) ≤ z (j+k)*k*(v-j) := by
  have step : ∀ t ∈ Finset.range k,
      (i+v+2)*(z (j+t+1)-z (j+t)) ≤
        z (j+k)*(v+(k : ℝ)-j-2*t-1) := by
    intro t ht
    have hlt : t < k := Finset.mem_range.mp ht
    have ht' : (t : ℝ)+1 ≤ k := by exact_mod_cast hlt
    calc
      _ ≤ (i+v+k+1-t)*(z (j+t+1)-z (j+t)) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hmono t hlt))
      _ = (v+(k : ℝ)-j-2*t-1)*z (j+t+1) := by linarith only [hrec t hlt]
      _ ≤ _ := by
        rw [mul_comm (v+(k : ℝ)-j-2*t-1) (z (j+t+1))]
        exact mul_le_mul_of_nonneg_right (hmax t hlt) (by linarith)
  have h := Finset.sum_le_sum step
  simp_rw [Nat.add_assoc] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub (fun t => z (j+t)), suffix_weight] at h
  simpa [mul_assoc] using h

theorem improved_mass_bound {j : Type*} {i v last sum rhs : ℝ}
    {s : Finset j} {weight value correction : j → ℝ}
    (hpos : 0 < last) (hK : 0 ≤ i+v+2)
    (hweights : ∀ x ∈ s, 0 ≤ weight x)
    (hleft : (∑ x ∈ s, weight x * value x) = sum)
    (hright : sum ≤ rhs*last)
    (hdrop : ∀ x ∈ s, (i+v+2)*(last-value x) ≤ last*correction x) :
    (i+v+2)*((∑ x ∈ s, weight x)-rhs) ≤ ∑ x ∈ s, weight x*correction x := by
  have h₁ : (∑ x ∈ s, weight x)*last - rhs*last ≤
      ∑ x ∈ s, weight x*(last-value x) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hleft]
    linarith
  have h₂ : ∑ x ∈ s, weight x*((i+v+2)*(last-value x)) ≤
      ∑ x ∈ s, weight x*(last*correction x) := by
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hdrop x hx) (hweights x hx)
  have he₁ : ∑ x ∈ s, weight x*((i+v+2)*(last-value x)) =
      (i+v+2)*(∑ x ∈ s, weight x*(last-value x)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he₂ : ∑ x ∈ s, weight x*(last*correction x) =
      (∑ x ∈ s, weight x*correction x)*last := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he₁, he₂] at h₂
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (i+v+2)*((∑ x ∈ s, weight x)*last-rhs*last) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ hK).trans h₂

#print axioms suffix_drop
#print axioms improved_mass_bound

end PascalWeightedDrop
