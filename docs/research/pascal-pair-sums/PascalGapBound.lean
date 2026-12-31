import PascalWeightedDrop

namespace PascalGapDrop

open scoped BigOperators

theorem normalized_binomial_step {n i m v j : ℕ}
    (hn : n = 2*i+(m+1)+v) (hj : j ≤ m) :
    ((n+1).choose (i+(j+1)+1) : ℝ) * ((i : ℝ)+j+2) =
      ((n+1).choose (i+j+1) : ℝ) * ((i : ℝ)+v+((m : ℝ)+1)-j) := by
  have h := Nat.choose_succ_right_eq (n+1) (i+j+1)
  have hs : n+1-(i+j+1) = i+v+(m+1)-j := by omega
  rw [hs, show i+j+1+1 = i+(j+1)+1 by omega] at h
  have ht := congrArg (fun k : ℕ => (k : ℝ)) h
  push_cast [Nat.cast_sub (by omega : j ≤ i+v+(m+1))] at ht
  convert ht using 1
  ring

theorem scaled_binomial (n i j : ℕ) :
    ((n : ℝ)+1) * n.choose (i+j) = ((n+1).choose (i+j+1) : ℝ)*((i : ℝ)+j+1) := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.add_one_mul_choose_eq n (i+j))
  push_cast at h
  exact h

private theorem weight_sum (v : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (v + (m : ℝ) - 2 * (j : ℝ) - 1)) = m * v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : ∑ j ∈ Finset.range m, (v + ((m : ℝ) + 1) - 2 * (j : ℝ) - 1) =
        (∑ j ∈ Finset.range m, (v + (m : ℝ) - 2 * (j : ℝ) - 1)) + m := by
      calc
        _ = ∑ j ∈ Finset.range m, ((v + (m : ℝ) - 2 * (j : ℝ) - 1) + 1) := by
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [h, ih]
    ring

theorem normalized_drop {i v : ℝ} {m : ℕ} {z : ℕ → ℝ}
    (hv : (m : ℝ) + 1 ≤ v)
    (hmono : ∀ j < m, z j ≤ z (j + 1))
    (hmax : ∀ j ≤ m, z j ≤ z m)
    (hrec : ∀ j < m, z (j + 1) * (i + j + 2) =
      z j * (i + v + (m : ℝ) + 1 - j)) :
    (i + v + 2) * (z m - z 0) ≤ z m * m * v := by
  have step : ∀ j ∈ Finset.range m,
      (i + v + 2) * (z (j+1) - z j) ≤
        z m * (v + (m : ℝ) - 2 * (j : ℝ) - 1) := by
    intro j hj
    have hl : j < m := Finset.mem_range.mp hj
    have hcast : (j : ℝ) + 1 ≤ m := by exact_mod_cast hl
    calc
      _ ≤ (i + v + (m : ℝ) + 1 - j) * (z (j+1) - z j) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hmono j hl))
      _ = z (j+1) * (v + (m : ℝ) - 2 * (j : ℝ) - 1) := by
        linarith only [hrec j hl]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmax _ (by omega)) (by linarith)
  have h := Finset.sum_le_sum step
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub, weight_sum] at h
  simpa only [mul_assoc] using h

theorem weighted_collision_bound {i v leftMass rightMass first last sum : ℝ} {m : ℕ}
    (hpos : 0 < last) (hsize : 0 ≤ i + v + 2) (hleft : 0 ≤ leftMass)
    (hl : leftMass * first ≤ sum) (hr : sum ≤ rightMass * last)
    (hdrop : (i + v + 2) * (last - first) ≤ last * m * v) :
    (i + v + 2) * (leftMass - rightMass) ≤ leftMass * m * v := by
  have h : (leftMass - rightMass) * last ≤ leftMass * (last - first) := by
    linarith only [hl.trans hr]
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (i + v + 2) * ((leftMass - rightMass) * last) := by ring
    _ ≤ (i + v + 2) * (leftMass * (last - first)) := mul_le_mul_of_nonneg_left h hsize
    _ = leftMass * ((i + v + 2) * (last - first)) := by ring
    _ ≤ leftMass * (last * m * v) := mul_le_mul_of_nonneg_left hdrop hleft
    _ = _ := by ring

theorem left_longer_cap {i v d a c : ℝ}
    (hi : 0 ≤ i) (hv : d ≤ v) (hd : 0 < d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ d)
    (hbound : (i+v+2) * (a*(v+d-a)-c*(v-d+c)) ≤ a*(v+d-a)*(d-1)*v) :
    (a-c)*(i+v+2) ≤ a*(v+d-a)*(d-1) := by
  have hdiff : (a-c)*v ≤ a*(v+d-a)-c*(v-d+c) := by
    nlinarith only [mul_nonneg ha (show 0 ≤ d-a by linarith),
      mul_nonneg hc (show 0 ≤ d-c by linarith)]
  have hmul := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ i+v+2 by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < v by linarith)
  calc
    _ = (i+v+2)*((a-c)*v) := by ring
    _ ≤ _ := hmul.trans hbound

#print axioms normalized_drop
#print axioms weighted_collision_bound
#print axioms left_longer_cap

private theorem interval_sum {B z : ℕ → ℝ} {v d : ℝ} {j len : ℕ}
    (hstep : ∀ k < len, B (j+k+1) - B (j+k) =
      (v+d-2*(↑j+↑k)-1)*z (j+k)) :
    B (j+len) - B j = ∑ k ∈ Finset.range len, (v+d-2*(↑j+↑k)-1)*z (j+k) := by
  calc
    _ = ∑ k ∈ Finset.range len, (B (j+(k+1)) - B (j+k)) := by
      simpa using (Finset.sum_range_sub (fun k => B (j+k)) len).symm
    _ = _ := Finset.sum_congr rfl fun k hk => by
      rw [← Nat.add_assoc]; exact hstep _ (Finset.mem_range.mp hk)

private theorem interval_mass {B z : ℕ → ℝ} {v d low high : ℝ} {j len : ℕ}
    (hstep : ∀ k < len, B (j+k+1) - B (j+k) =
      (v+d-2*(↑j+↑k)-1)*z (j+k))
    (hpos : ∀ k < len, 0 ≤ v+d-2*(↑j+↑k)-1)
    (hb : ∀ k < len, low ≤ z (j+k) ∧ z (j+k) ≤ high) :
    (len : ℝ)*(v+d-2*j-len)*low ≤ B (j+len)-B j ∧
      B (j+len)-B j ≤ (len : ℝ)*(v+d-2*j-len)*high := by
  have total : ∑ k ∈ Finset.range len, (v+d-2*(↑j+↑k)-1) =
      (len : ℝ)*(v+d-2*j-len) := by
    rw [← weight_sum (v+d-2*j-len) len]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hbtotal := interval_sum hstep
  rw [← total, hbtotal, Finset.sum_mul, Finset.sum_mul]
  constructor
  · exact Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hb k (Finset.mem_range.mp hk)).1 (hpos k (Finset.mem_range.mp hk))
  · exact Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hb k (Finset.mem_range.mp hk)).2 (hpos k (Finset.mem_range.mp hk))

/-- A shape-sensitive necessary bound for a collision in the admissible half-row. -/
theorem binomial_collision_bound_refined {n i m a c v : ℕ}
    (hv : m+1 ≤ v) (hn : n = 2*i+(m+1)+v)
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ m+1)
    (he : n.choose i + n.choose (i+(m+1)) =
      n.choose (i+a) + n.choose (i+(m+1-c))) :
    let d : ℝ := (m : ℝ)+1
    let L : ℝ := (a : ℝ)*(v+d-a)
    let R : ℝ := (c : ℝ)*(v-d+c)
    ((i : ℝ)+v+2)*(L-R) ≤
      ∑ j ∈ Finset.range a, (v+d-2*(j : ℝ)-1)*((m : ℝ)-j)*(v-j) := by
  let z (j : ℕ) : ℝ := (n+1).choose (i+j+1)
  let B (j : ℕ) : ℝ := ((n : ℝ)+1) * n.choose (i+j)
  let d : ℝ := (m : ℝ)+1
  have hvr : d ≤ (v : ℝ) := by dsimp [d]; exact_mod_cast hv
  have hrec (j : ℕ) (hj : j ≤ m) :
      z (j+1) * ((i : ℝ)+j+2) = z j * ((i : ℝ)+v+d-j) := by
    exact normalized_binomial_step hn hj
  have hmono (j : ℕ) (hj : j < m) : z j ≤ z (j+1) := by
    dsimp [z]
    rw [show i+(j+1)+1 = (i+j+1)+1 by omega]
    exact_mod_cast Nat.choose_le_succ_of_lt_half_left (n := n+1) (r := i+j+1) (by omega)
  have hmon : Monotone fun j => z (min j m) := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hj : j < m
    · simpa [Nat.min_eq_left hj.le, Nat.min_eq_left (show j+1 ≤ m by omega)] using hmono j hj
    · simp [Nat.min_eq_right (show m ≤ j by omega), Nat.min_eq_right (show m ≤ j+1 by omega)]
  have hends (j : ℕ) (hj : j ≤ m) : z 0 ≤ z j ∧ z j ≤ z m := by
    constructor
    · simpa [Nat.min_eq_left hj] using hmon (Nat.zero_le j)
    · simpa [Nat.min_eq_left hj] using hmon hj
  have hscale (j : ℕ) : B j = z j * ((i : ℝ)+j+1) := scaled_binomial n i j
  have hchange (j : ℕ) (hj : j ≤ m) :
      B (j+1)-B j = ((v : ℝ)+d-2*j-1)*z j := by
    rw [hscale, hscale, Nat.cast_add, Nat.cast_one]
    linarith only [hrec j hj]
  have hnon (j : ℕ) (hj : j ≤ m) : 0 ≤ (v : ℝ)+d-2*j-1 := by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    dsimp [d] at hvr ⊢
    linarith
  have hL := interval_sum (B := B) (z := z) (v := v) (d := d) (j := 0) (len := a)
    (fun k hk => by simpa using hchange k (by omega))
  let j := m+1-c
  have hjc : j+c = m+1 := by dsimp [j]; omega
  obtain ⟨_, hR⟩ := interval_mass (B := B) (z := z) (v := v) (d := d)
    (low := z 0) (high := z m) (j := j) (len := c)
    (fun k hk => by simpa only [Nat.cast_add] using hchange (j+k) (by omega))
    (fun k hk => by simpa only [Nat.cast_add] using hnon (j+k) (by omega))
    (fun k hk => hends _ (by omega))
  have hcast := congrArg (fun k : ℕ => (k : ℝ)) hjc
  push_cast at hcast
  have hjr : (v : ℝ)+d-2*j-c = (v : ℝ)-d+c := by dsimp [d]; linarith
  rw [hjc, hjr] at hR
  have he' : B 0+B (m+1) = B a+B j := by
    have h := congrArg (fun k : ℕ => ((n : ℝ)+1)*(k : ℝ)) he
    push_cast at h
    simpa [B, j, mul_add] using h
  have hp : 0 < z m := by dsimp [z]; exact_mod_cast Nat.choose_pos (by omega : i+m+1 ≤ n+1)
  have hm (j : ℕ) (hj : j < a) :
      ((i : ℝ)+v+2)*(z m-z j) ≤ z m*((m : ℝ)-j)*(v-j) := by
    let k := m-j
    have hjk : j+k = m := by dsimp [k]; omega
    have hjkr : (j : ℝ)+k = m := by exact_mod_cast hjk
    have hkr : (k : ℝ) = (m : ℝ)-j := by linarith
    have h := PascalWeightedDrop.suffix_drop (i := (i : ℝ)) (j := j) (k := k) (z := z)
      (by linarith : (j : ℝ)+k+1 ≤ (v : ℝ))
      (fun t ht => hmono (j+t) (by omega))
      (fun t ht => by rw [hjk]; exact (hends _ (by omega)).2)
      (fun t ht => by
        have hr : (i : ℝ)+v+d-↑(j+t) = (i : ℝ)+v+k+1-t := by
          rw [Nat.cast_add]
          dsimp only [d]
          linarith
        have hh := hrec (j+t) (by omega)
        rw [hr] at hh
        simpa only [Nat.cast_add, add_assoc] using hh)
    simpa only [hjk, hkr] using h
  have hsum : (∑ j ∈ Finset.range a, ((v : ℝ)+d-2*j-1)) = (a : ℝ)*(v+d-a) := by
    rw [← weight_sum ((v : ℝ)+d-a) a]
    exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp only
  rw [← hsum]
  have h := PascalWeightedDrop.improved_mass_bound (i := (i : ℝ)) (v := (v : ℝ))
    (last := z m) (sum := B a-B 0) (rhs := (c : ℝ)*(v-d+c)) (s := Finset.range a)
    (weight := fun k => (v : ℝ)+d-2*k-1) (value := z)
    (correction := fun k => ((m : ℝ)-k)*(v-k)) hp (by positivity)
    (fun k hk => hnon k (by have := Finset.mem_range.mp hk; omega))
    (by simpa using hL.symm)
    (by convert hR using 1; linarith only [he'])
    (fun k hk => by simpa only [mul_assoc] using hm k (Finset.mem_range.mp hk))
  simpa only [mul_assoc] using h

#print axioms binomial_collision_bound_refined

/-- The earlier common-weight bound follows by replacing each drop by the largest one. -/
theorem binomial_collision_bound {n i m a c v : ℕ}
    (hv : m+1 ≤ v) (hn : n = 2*i+(m+1)+v)
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ m+1)
    (he : n.choose i + n.choose (i+(m+1)) =
      n.choose (i+a) + n.choose (i+(m+1-c))) :
    let d : ℝ := (m : ℝ)+1
    let L : ℝ := (a : ℝ)*(v+d-a)
    let R : ℝ := (c : ℝ)*(v-d+c)
    ((i : ℝ)+v+2)*(L-R) ≤ L*m*v := by
  let d : ℝ := (m : ℝ)+1
  have hvr : d ≤ (v : ℝ) := by dsimp [d]; exact_mod_cast hv
  have hsum : (∑ j ∈ Finset.range a, ((v : ℝ)+d-2*j-1)) = (a : ℝ)*(v+d-a) := by
    rw [← weight_sum ((v : ℝ)+d-a) a]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hb := binomial_collision_bound_refined hv hn ha hc hac he
  dsimp only at hb ⊢
  refine hb.trans ?_
  calc
    _ = ∑ j ∈ Finset.range a, ((v : ℝ)+d-2*j-1)*(((m : ℝ)-j)*(v-j)) := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j ∈ Finset.range a, ((v : ℝ)+d-2*j-1)*((m : ℝ)*v) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
      have hjmr : (j : ℝ) ≤ m := by exact_mod_cast hjm
      have hjr : 0 ≤ (j : ℝ) := by positivity
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul (by linarith) (by linarith) (by dsimp [d] at hvr; linarith)
          (by positivity)
      · dsimp [d] at hvr ⊢; linarith
    _ = _ := by rw [← Finset.sum_mul, hsum]; ring

#print axioms binomial_collision_bound

/-- For longer left interval the starting-index bound retains the gap imbalance. -/
theorem left_longer_collision_cap {n i m a c v : ℕ}
    (hv : m+1 ≤ v) (hn : n = 2*i+(m+1)+v)
    (hc : 0 < c) (hca : c < a) (hac : a+c ≤ m+1)
    (he : n.choose i + n.choose (i+(m+1)) =
      n.choose (i+a) + n.choose (i+(m+1-c))) :
    ((a : ℝ)-c)*((i : ℝ)+v+2) ≤ (a : ℝ)*(v+m+1-a)*m := by
  let d : ℝ := (m : ℝ)+1
  have hbound := binomial_collision_bound hv hn (hc.trans hca) hc hac he
  have hvr : d ≤ (v : ℝ) := by dsimp [d]; exact_mod_cast hv
  have hacr : (a : ℝ)+c ≤ d := by dsimp [d]; exact_mod_cast hac
  have hform : ((i : ℝ)+v+2)*((a : ℝ)*(v+d-a)-c*(v-d+c)) ≤
      (a : ℝ)*(v+d-a)*(d-1)*v := by
    dsimp [d]
    simpa only [add_sub_cancel_right, add_assoc] using hbound
  have h := left_longer_cap (i := i) (v := v) (d := d) (a := a) (c := c)
    (by positivity) hvr (by dsimp [d]; positivity) (by positivity) (by positivity) hacr hform
  dsimp [d] at h
  simpa only [add_sub_cancel_right, add_assoc] using h

#print axioms left_longer_collision_cap

end PascalGapDrop
