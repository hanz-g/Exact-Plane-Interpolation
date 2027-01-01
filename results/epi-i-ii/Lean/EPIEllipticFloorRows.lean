import EPIEllipticPairBounds

/-! Floor rows on any interval of a string of weights. The slope may be exactly one half. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n i j : ℕ} {h x : ℤ} {m l : ℕ → ℤ}
variable {a : ℤ} {z : ℝ} {o : ℕ}

def rows (a : ℤ) (z : ℝ) (o i : ℕ) := a - ⌊(o+(i:ℝ))*z⌋

theorem floor_range {r s u v : ℝ} (h : r+s=u+v) : ⌊r⌋ + ⌊s⌋ ≤ ⌊u⌋ + ⌊v⌋ + 1 := by
  have p : (⌊r⌋:ℝ)+⌊s⌋ < ⌊u⌋+⌊v⌋+2 := by
    linarith [Int.floor_le r,Int.floor_le s,Int.lt_floor_add_one u,Int.lt_floor_add_one v]
  have q : ⌊r⌋+⌊s⌋ < ⌊u⌋+⌊v⌋+2 := by exact_mod_cast p
  omega

theorem rows_narrow (n : ℕ) (a : ℤ) (z : ℝ) (o : ℕ) :
    Narrow n (rows a z o) := by
  intro i u j v
  have e : (o+(j:ℝ))*z+(o+((n-j:ℕ):ℝ))*z =
      (o+(i:ℝ))*z+(o+((n-i:ℕ):ℝ))*z := by
    rw [Nat.cast_sub u,Nat.cast_sub v]; ring
  have := floor_range e
  unfold pairRows rows
  omega

theorem rows_gentle (p : 0 ≤ z) (q : z ≤ 1/2) (n o : ℕ) (a : ℤ) :
    Gentle n (rows a z o) := by
  intro i j e _ t
  have u : (o+(i:ℝ))*z ≤ (o+(j:ℝ))*z := by gcongr
  have v : (o+(j:ℝ))*z ≤ (o+(i:ℝ))*z + 1 := by
    have r : (j:ℝ) ≤ i+2 := by exact_mod_cast t
    nlinarith [mul_le_mul_of_nonneg_right r p]
  have b := Int.floor_mono v
  rw [Int.floor_add_one] at b
  have := Int.floor_mono u
  unfold rows
  omega

theorem rows_large (p : 0 ≤ z) (q : ((o:ℝ)+n)*z < a-1) :
    ∀ i ≤ n, 2 ≤ rows a z o i := by
  intro i e
  have a' : (o+(i:ℝ))*z ≤ (o+(n:ℝ))*z := by gcongr
  have b : ⌊(o+(i:ℝ))*z⌋ < a-1 := by
    exact_mod_cast (Int.floor_le ((o+(i:ℝ))*z)).trans_lt (a'.trans_lt q)
  unfold rows
  omega

theorem reduce (p : Narrow n m) (q : (n+1:ℤ)*h ≤ 2*amount n m) :
    ∀ i ≤ n, adjust n h m i ≤ m i := by
  intro i j
  have v := p.above q i j
  unfold pairRows at v
  exact (mid_between _ _ _).2.trans (max_le le_rfl (by omega))

theorem enlarge (p : Narrow n m) (q : 2*amount n m ≤ (n+1:ℤ)*h) :
    ∀ i ≤ n, m i ≤ adjust n h m i := by
  intro i j
  have v := p.below q i j
  unfold pairRows at v
  exact (le_min le_rfl (by omega)).trans (mid_between _ _ _).1

end
end EPI.Elliptic
