import EPI.CobleMinors

/-! Check the three exceptional determinants twice. In the affine chart with columns 1, y, x their next digits are precisely 6, 6, 6θ. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

variable {R : Type*} [CommRing R]
def three (v : Ten → R × R) (m : ℕ) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => hasse v (rlabel m i.val) (clabel m j.val)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem special517 :
    (square (digits (ZMod 13)) 517).det = 0 ∧
    (square (digits (ZMod (13^2))) 517).det = entry 78 0 := by
  change (three (digits (ZMod 13)) 517).det = 0 ∧
    (three (digits (ZMod (13^2))) 517).det = entry 78 0
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  decide +kernel

theorem special265 :
    (square (digits (ZMod 13)) 265).det = 0 ∧
    (square (digits (ZMod (13^2))) 265).det = entry 78 0 := by
  change (three (digits (ZMod 13)) 265).det = 0 ∧
    (three (digits (ZMod (13^2))) 265).det = entry 78 0
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  decide +kernel

theorem special770 :
    (square (digits (ZMod 13)) 770).det = 0 ∧
    (square (digits (ZMod (13^2))) 770).det = entry 0 78 := by
  change (three (digits (ZMod 13)) 770).det = 0 ∧
    (three (digits (ZMod (13^2))) 770).det = entry 0 78
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  decide +kernel

theorem special {m : ℕ} (h : exception m) :
    (square (digits (ZMod 13)) m).det = 0 ∧ (square (digits (ZMod (13^2))) m).det ≠ 0 := by
  simp only [exception,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl
  · exact ⟨special517.1,by rw [special517.2];decide +kernel⟩
  · exact ⟨special265.1,by rw [special265.2];decide +kernel⟩
  exact ⟨special770.1,by rw [special770.2];decide +kernel⟩

def count (d : ℕ) := (List.range 1024).countP fun m => deg m == d
def countUnit (d : ℕ) := (List.range 1024).countP fun m => deg m == d && !exception m

theorem numbers :
    count 1 = 120 ∧ count 2 = 210 ∧ count 3 = 120 ∧ count 4 = 1 ∧
    countUnit 1 = 117 ∧ countUnit 2 = 210 ∧ countUnit 3 = 120 ∧ countUnit 4 = 1 ∧
    ((List.range 1024).countP fun m => size m == 2) = 45 := by
  decide +kernel

end
end EPI.Incidence.Coble
