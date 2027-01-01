import EPI.IncidenceTriangle
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Eliminating the eleven partner velocities from the affine incidence Jacobian. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

variable {R : Type*} [CommRing R]

abbrev splitJac (x : Point R) :=
  (jac x).submatrix (finSumFinEquiv (m:=22) (n:=11)) (finSumFinEquiv (m:=22) (n:=11))

abbrev partners (x : Point R) : Matrix (Fin 11) (Fin 11) R :=
  (splitJac x).toBlocks₂₂

/-- The derivative on the tangent graph of t' = 2/t.
The coefficient variables and then the representatives are the free columns. -/
def reduced (x : Point R) : Matrix (Fin 22) (Fin 22) R :=
  (splitJac x).toBlocks₁₁ - (splitJac x).toBlocks₁₂ * (partners x)⁻¹ *
    (splitJac x).toBlocks₂₁

theorem jac_det {x : Point R} (u : IsUnit (partners x).det) :
    (jac x).det = (partners x).det * (reduced x).det := by
  let : Invertible (partners x) :=
    ((partners x).isUnit_iff_isUnit_det.mpr u).invertible
  have a := Matrix.det_fromBlocks₂₂ (splitJac x).toBlocks₁₁ (splitJac x).toBlocks₁₂
    (splitJac x).toBlocks₂₁ (partners x)
  rw [Matrix.invOf_eq_nonsing_inv] at a
  unfold partners at a
  rw [Matrix.fromBlocks_toBlocks,splitJac,Matrix.det_submatrix_equiv_self] at a
  exact a

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem diag_partner :
    partners start = diagonal (fun i : Fin 11 => contact start (i.castAdd 11)) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> rfl

theorem partner_det : (partners start).det = entry 3 7 := by
  rw [diag_partner,Matrix.det_diagonal,← prod_eq]
  rfl

theorem partner_unit : IsUnit (partners start).det := by
  rw [partner_det]
  exact isUnit_iff_exists.mpr ⟨entry 8 3,rfl,rfl⟩

end Marked

end
end EPI.Incidence
