import EPI.IncidenceSample
import EPI.IncidenceIsolated

/-! A finite unit test controls all subsequent open conditions. The argument only uses the norm, without assuming the quadratic algebra is a field. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

open QuadraticAlgebra

theorem norm_map (x : O) : PadicInt.toZMod (norm x) = norm (red x) := by
  simp [norm_def,red,map_ofNat]

theorem unit_iff (x : O) : IsUnit x ↔ norm (red x) ≠ 0 := by
  rw [isUnit_iff_norm_isUnit,← norm_map]
  exact EPI.PadicLift.unit_iff.symm

theorem unit_of_red {x : O} (h : IsUnit (red x)) : IsUnit x := by
  rw [unit_iff]
  exact (isUnit_iff_norm_isUnit.mp h).ne_zero

theorem jac_unit : IsUnit (jac solution).det := by
  apply unit_of_red
  rw [jac,det_map,residue]
  exact jac_start_unit

theorem partner_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Point R) : (partners x).map f = partners (f ∘ x) := by
  have h := slope_map f system x x
  exact congrArg (fun M : Matrix Index Index S =>
    (M.submatrix (finSumFinEquiv (m:=22) (n:=11)) (finSumFinEquiv (m:=22) (n:=11))).toBlocks₂₂) h

theorem partners_unit : IsUnit (partners solution).det := by
  apply unit_of_red
  rw [RingHom.map_det,RingHom.mapMatrix_apply,partner_map,residue]
  exact partner_unit

theorem reduced_unit : IsUnit (reduced solution).det := by
  have e := jac_unit
  rw [jac_det partners_unit,IsUnit.mul_iff] at e
  exact e.2

end Marked

end
end EPI.Incidence
