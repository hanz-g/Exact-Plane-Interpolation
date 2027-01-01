import EPIEllipticBinaryLeading

/-! The normalized fibre coordinates reduce to 1 and ξ₀+X. This holds at every trace value. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]


theorem first (p : 0 < t) (ξ : P₀) :
    PowerSeries.map constantCoeff (fibre ξ (atom K t 0)) = 1 := by
  rw [leading (atom_decay p _) (atom_even _ _) ξ 0]
  · simp [grouped]
  intro d
  by_cases e : d = 0
  · simp [e,atom]
  have h : t*d^2 ≠ 0 := by positivity
  simp only [atom,Int.natAbs_natCast,ite_eq_right e]
  split
  · rw [map_pow,constantCoeff_X,zero_pow h]
  exact map_zero _

theorem second (p : 0 < t) (ξ : P₀) :
    PowerSeries.map constantCoeff (fibre ξ (oddPart K t)) = X+C (constantCoeff ξ) := by
  rw [leading (odd_decay p) (odd_even _) ξ 1]
  · simp [grouped,tracePoly]
  intro d
  by_cases e : d = 1
  · simp [e,oddPart]
  simp only [oddPart,Int.natAbs_natCast,ite_eq_right e]
  split
  · rename_i h
    have a : 1 < d := by rw [Int.even_iff] at h;omega
    have b : 0 < d^2-1 := Nat.sub_pos_of_lt (by nlinarith)
    rw [map_pow,constantCoeff_X,zero_pow (by positivity)]
  exact map_zero _

end
end EPI.Elliptic.Binary
