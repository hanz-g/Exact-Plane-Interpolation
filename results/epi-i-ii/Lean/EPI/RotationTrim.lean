import EPI.RotationBlocks

/-! Charge the excess interval length to disjoint last pairs or triples. The estimate works even if the entire interval is shorter than the tail. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

variable {s : Finset ℤ} {x y W H v : ℝ} {m : ℤ}

theorem Inside.trim (p : Inside s x y) (u : 0 ≤ W) (g : 0 < m)
    (z : Holes s ⌈H⌉ m) (r : (m:ℝ)*(y-x-W+1) ≤ y-H)
    (t : ((m:ℝ)-1)*(y-x-W+1) ≤ W) : (#s:ℤ) ≤ ⌈W⌉ := by
  let k := (⌈y⌉-⌈x⌉-⌈W⌉).toNat
  have l := card_le_card p.sub
  rw [Int.card_Ico] at l
  have n := Int.ceil_nonneg u
  by_cases c : ⌈y⌉-⌈x⌉ ≤ ⌈W⌉
  · omega
  have e : (k:ℤ) = ⌈y⌉-⌈x⌉-⌈W⌉ := by unfold k; omega
  have d : (k:ℝ) < y-x-W+1 := by
    have i := congrArg (fun a : ℤ => (a:ℝ)) e
    push_cast at i
    linarith only [i,Int.ceil_lt_add_one y,Int.le_ceil x,Int.le_ceil W]
  have a : ⌈x⌉ ≤ ⌈y⌉-m*(k:ℤ) := by
    have j := mul_le_mul_of_nonneg_left d.le (show (0:ℝ) ≤ (m:ℝ)-1 by
      exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m by omega)))
    have w : (m-1)*(k:ℤ) ≤ ⌈W⌉ := by exact_mod_cast j.trans (t.trans (Int.le_ceil W))
    linarith only [e,w]
  have b : ⌈H⌉ ≤ ⌈y⌉-m*(k:ℤ) := by
    rw [Int.ceil_le]
    push_cast
    have j := mul_le_mul_of_nonneg_left d.le (Int.cast_nonneg (R:=ℝ) g.le)
    linarith only [j,r,Int.le_ceil y]
  have f := blocks p.sub z g a b
  omega

theorem Inside.pairs (p : Inside s x (H+v)) (j : 16 ≤ v) (w : v/2 ≤ W)
    (z : Holes s ⌈H⌉ 2) (e : H+v-x ≤ W+0.425*v) : (#s:ℤ) ≤ ⌈W⌉ := by
  apply p.trim (by linarith) (by decide) z <;> push_cast <;> linarith

theorem Inside.triples (p : Inside s x (H+v)) (j : 16 ≤ v) (w : v/2 ≤ W)
    (z : Holes s ⌈H⌉ 3) (e : H+v-x ≤ W+0.05*v) : (#s:ℤ) ≤ ⌈W⌉ := by
  apply p.trim (by linarith) (by decide) z <;> push_cast <;> linarith

end
end EPI.Moment.Rotation
