import EPIPaperIOriginalX0ClosedFrameSubopen
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! The genuine J-sheaf sections, multiplied by the same restricted X₀
frame, have exactly the native closed kernel inside the frame span. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0FramedIdealRange

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalX0ClosedFrameSubopen

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)
variable (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π)

def frameLin : Γ(Y, U) →ₗ[Γ(Y, U)] Γ(pulledTwist π D, U) :=
  LinearMap.toSpanSingleton Γ(Y, U) Γ(pulledTwist π D, U) (frameOn π D U hU)

def framedIdealLin : Γ(J.sheaf, U) →ₗ[Γ(Y, U)] Γ(pulledTwist π D, U) :=
  (frameLin π D U hU).comp (J.sheafι.appₗ U)

/-- The image of the actual ideal inclusion multiplied by the same
original frame, without presupposing that the frame spans. -/
theorem native_framedIdeal_range :
    LinearMap.range (framedIdealLin π J D U hU) =
      LinearMap.range (frameLin π D U hU) ⊓ ((nativeClosedUnit π J D).appₗ U).ker := by
  let F := frameLin π D U hU
  let q := nativeClosedUnit π J D
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := LinearMap.mem_range.mp hx
    let a := (J.sheafι.appₗ U) s
    have hFx : F a = x := hs
    have ha : a ∈ J.sections U := J.sheafι_app_mem U s
    have hk : q.app U (F a) = 0 :=
      (original_closedUnit_frame_smul_eq_zero_iff π J D U hU a).mpr ha
    exact ⟨LinearMap.mem_range.mpr ⟨a, hFx⟩, LinearMap.mem_ker.mpr
      ((congrArg (fun t : Γ(pulledTwist π D, U) => q.appₗ U t) hFx.symm).trans
        ((Scheme.Modules.Hom.appₗ_apply q U (F a)).trans hk))⟩
  · intro hx
    change x ∈ LinearMap.range F ∧ x ∈ (q.appₗ U).ker at hx
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hx.1
    have hZero : q.app U (F a) = 0 :=
      (Scheme.Modules.Hom.appₗ_apply q U (F a)).symm.trans
        ((congrArg (fun t : Γ(pulledTwist π D, U) => q.appₗ U t) ha).trans
          (LinearMap.mem_ker.mp hx.2))
    have hIdeal : a ∈ J.sections U :=
      (original_closedUnit_frame_smul_eq_zero_iff π J D U hU a).mp hZero
    refine LinearMap.mem_range.mpr ⟨J.sectionMk a hIdeal, ?_⟩
    change F ((J.sheafι.appₗ U) (J.sectionMk a hIdeal)) = x
    exact (congrArg (fun z : Γ(Y, U) => F z)
      ((Scheme.Modules.Hom.appₗ_apply J.sheafι U (J.sectionMk a hIdeal)).trans
        (J.sheafι_app_sectionMk a hIdeal))).trans ha

/-- Once this very scalar frame is trivializing on U, these are the
sectionwise injectivity and exact range required for kernel transport. -/
theorem native_framedIdeal_injective_and_range_of_frame
    (hFrame : Function.Bijective (frameLin π D U hU)) :
    Function.Injective (framedIdealLin π J D U hU) ∧
      LinearMap.range (framedIdealLin π J D U hU) = ((nativeClosedUnit π J D).appₗ U).ker := by
  refine ⟨fun s t h => J.sheafι_app_injective U (hFrame.1 h), ?_⟩
  rw [native_framedIdeal_range π J D U hU, LinearMap.range_eq_top.mpr hFrame.2, top_inf_eq]

end
end EPIPaperI.OriginalX0FramedIdealRange
