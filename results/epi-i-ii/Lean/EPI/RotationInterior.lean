import EPI.RotationBlockTest

/-! Upper count when the two comparison endpoints stay in the finite range. The fourth-end count is a clipped integer interval. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Profile

variable {u : Profile} {s : Finset ℤ} {β A : ℝ} {a : ℕ}

def Covers (u : Profile) (a : ℕ) (β A : ℝ) (s : Finset ℤ) :=
  ∀ i : ℤ, 0 ≤ i → i < (a:ℤ) → u.hit u.D β A i → i ∈ s

theorem interior (e : 0.38+u.σ ≤ u.ω) (p : 0 ≤ u.X A) (q : u.Y A ≤ a)
    (z : u.Covers a β A s) : ⌈A/u.σ⌉ ≤ (#s:ℤ) := by
  obtain ⟨H,θ,k,x,y,b,g⟩ := u.choose β A
  have v : H+u.v ≤ a := by
    rw [g]
    have h := mul_nonneg x (show 0 ≤ u.v by linarith only [u.long])
    linarith only [q,h]
  apply weighted e y.le (width_eq g)
  intro i l h t
  exact z i (by exact_mod_cast (p.trans l)) (by exact_mod_cast h.trans_le v)
    ⟨full_left l β,full_right b g x h t⟩

def initial (a : ℕ) (W : ℝ) := Ico (0:ℤ) (min (a:ℤ) ⌈W⌉)

theorem prefix_iff {W : ℝ} {i : ℤ} :
    i ∈ initial a W ↔ 0 ≤ i ∧ i < (a:ℤ) ∧ (i:ℝ) < W := by
  rw [initial,mem_Ico,lt_min_iff,Int.lt_ceil]

theorem prefix_card (a : ℕ) (W : ℝ) :
    (#(initial a W):ℤ) = min (a:ℤ) (max 0 ⌈W⌉) := by
  rw [initial,Int.card_Ico]
  omega

theorem interior_count (e : 0.38+u.σ ≤ u.ω) (p : 0 ≤ u.X A) (q : u.Y A ≤ a)
    (z : u.Covers a β A s) : #(initial a (A/u.σ)) ≤ #s := by
  have := interior e p q z
  have := prefix_card a (A/u.σ)
  omega

end Profile

end
end EPI.Moment.Rotation
