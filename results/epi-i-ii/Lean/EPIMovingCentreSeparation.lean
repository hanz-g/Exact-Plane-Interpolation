import EPI.SeamMarkedPlaneCover
import EPIFirstOrderPlaneEquation

/-! Distinct central marks suffice over every dual-number tangent vector. -/
namespace EPI.Incidence.Coble.Hartogs
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice ProjectiveMarks
noncomputable section
set_option autoImplicit false
universe u
variable {A : Type u} [CommRing A] {K : Type u} [Field K] {v : Ten → K × K}

def coordinates (b : Ten → A × A) : Ten → Fin 2 → A :=
  fun j => markCoordinate (b j)

theorem separate_motion (e : Function.Injective v) (w : Motion K) :
    Separated (coordinates (movingSites v w)) := by
  intro j k h
  by_cases x : (v k).1 = (v j).1
  · have y : (v k).2 ≠ (v j).2 := fun y => h (e (Prod.ext x y).symm)
    exact ⟨1,TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr y))⟩
  · exact ⟨0,TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr x))⟩

end
end EPI.Incidence.Coble.Hartogs
