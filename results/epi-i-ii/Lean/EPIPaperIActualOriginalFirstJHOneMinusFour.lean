import EPIPaperIActualOriginalFirstNormalizedJRestrictionMinusFour
import EPIPaperIActualOriginalFirstSexticRestrictionCohomologyData

/-! Original Lemma 2.4: the same old marked sheaf M_J and the same
actual normalization yield the actual K-linear restriction map to
H¹(O(-4)), with its native value and dimension three. This identifies
the obstruction space; the geometric transverse disk's extension
class is not asserted by this lemma. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble EPI.ActualSiteTensorSection
open BiranII.NativeClosedImmersionCohomology BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {W : Ten → Fin 2 → PowerSeries K}

/-- The actual chosen E can be used here with its same ground and plane
readbacks. The resulting linear equivalence is the native cohomology
of that very line iso composed with actual restriction. -/
theorem actual_original_first_J_HOne_minus_four
    (V : LocalDisk.Cover Y s) (d : Separated (specialList e))
    (L : FiberEquation.Limit V W)
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hE : E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
    (hMap : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e) :
    let M := originalFirstNormalWeightedLine K e
    let P := ProjCoordinates.space K 1
    let T := Proj.twistingSheaf (homogeneousSubmodule (Fin 2) K) (-4)
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    let _ : P.Over (Spec (CommRingCat.of K)) := ⟨ProjCoordinates.ground K 1⟩
    let j : P ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
    let _ : IsClosedImmersion j :=
      inferInstanceAs (IsClosedImmersion (E.inv ≫ (FiberEquation.center V).subschemeι))
    ∃ hj : j.IsOver (Spec (CommRingCat.of K)),
      let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
      ∃ r : Cohomology M 1 ≃ₗ[K] Cohomology T 1,
        (∀ x, r x =
          cohomologyMapBaseLinear K P (actualOriginalFirstNormalizedJRestrictionIso K V E hMap).hom 1
            (nativeCohomologyPushforwardBaseLinearEquiv j K ((Scheme.Modules.pullback j).obj M) 1
              (cohomologyMapBaseLinear K (central e) (nativePushPullLineUnit j M) 1 x))) ∧
        Module.Finite K (Cohomology M 1) ∧ Module.finrank K (Cohomology M 1) = 3 := by
  intro M P T oX oP j hClosed
  let _ : (central e).Over (Spec (CommRingCat.of K)) := oX
  let _ : P.Over (Spec (CommRingCat.of K)) := oP
  let _ : IsClosedImmersion j := hClosed
  obtain ⟨hj,_hZero,_hZero0,hFinN,hRankN,a,ha⟩ :=
    actual_original_first_sextic_rational_restriction_cohomology_data K V d L E hE
  let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
  let b := actualOriginalFirstNormalizedJRestrictionIso K V E hMap
  let r : Cohomology M 1 ≃ₗ[K] Cohomology T 1 :=
    a.trans (cohomologyBaseLinearEquivOfIso K b 1)
  let _ : Module.Finite K (Cohomology ((Scheme.Modules.pullback j).obj M) 1) := hFinN
  refine ⟨hj,r,?_,Module.Finite.equiv a.symm,a.finrank_eq.trans hRankN⟩
  intro x
  change cohomologyBaseLinearEquivOfIso K b 1 (a x) = _
  exact (cohomologyBaseLinearEquivOfIso_apply K b 1 (a x)).trans
    (congrArg (cohomologyMapBaseLinear K P b.hom 1) (ha x))

end
end EPI.Incidence.Coble.FirstNormalNativeLine
