import EPIPaperICriticalOriginalRelativeMarkedHasseTruncation
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! The intrinsic actual marked-power quotient is finite free over the
same DVR with basis dual to its literal ordered low Hasse coefficients. -/
namespace EPIPaperI.CriticalOriginalRelativeMarkedHasseFreeQuotient
open MvPolynomial EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalMarkedPolynomialForwardLift
open EPIPaperI.CriticalOriginalRelativeMarkedHassePower

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
open EPIPaperI.CriticalOriginalRelativeMarkedHasseTruncation

def actualMarkedPowerHasseEquiv (p : Marks k) (i : Fin 10) (n : ℕ) :
    (Plane k ⧸ (mark p i) ^ n) ≃ₗ[Base k] (MarkedHasseIndex n → Base k) := by
  let I : Ideal (Plane k) := (mark p i) ^ n
  let f := actualMarkedHasseTruncation p i n
  have hk : I.restrictScalars (Base k) = f.ker := by
    ext F
    exact (actualMarkedHasseTruncation_eq_zero_iff p i n F).symm.trans
      (LinearMap.mem_ker (f := f)).symm
  exact (Submodule.Quotient.restrictScalarsEquiv (Base k) I).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans
      (f.quotKerEquivOfSurjective (actualMarkedHasseTruncation_surjective p i n)))

theorem actualMarkedPowerHasseEquiv_mk (p : Marks k) (i : Fin 10) (n : ℕ)
    (F : Plane k) (d : MarkedHasseIndex n) :
    actualMarkedPowerHasseEquiv p i n (Ideal.Quotient.mk ((mark p i) ^ n) F) d =
      (shiftToMarkedOrigin (markCoordinate (p i)) F).coeff d.val := rfl

def actualMarkedPowerHasseBasis (p : Marks k) (i : Fin 10) (n : ℕ) :
    Module.Basis (MarkedHasseIndex n) (Base k) (Plane k ⧸ (mark p i) ^ n) := by
  classical
  letI : Fintype (MarkedHasseIndex n) := Fintype.ofFinite _
  exact (Pi.basisFun (Base k) (MarkedHasseIndex n)).map (actualMarkedPowerHasseEquiv p i n).symm

theorem actualMarkedPowerHasseBasis_finite (p : Marks k) (i : Fin 10) (n : ℕ) :
    Module.Finite (Base k) (Plane k ⧸ (mark p i) ^ n) := by
  let _ : Fintype (MarkedHasseIndex n) := Fintype.ofFinite _
  exact Module.Finite.of_basis (actualMarkedPowerHasseBasis p i n)

end
end EPIPaperI.CriticalOriginalRelativeMarkedHasseFreeQuotient
