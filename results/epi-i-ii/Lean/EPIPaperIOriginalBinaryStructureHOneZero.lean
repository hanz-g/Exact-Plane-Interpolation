import EPIPaperISexticProjectiveCover
import BiranIINativeAttachingBinaryHOneZero
import BiranIINativeSchemeIsoPullbackCohomology
import BiranIIOriginalLabelledProjectiveSpace
import EPIActualPullbackOpenFrame

/-! Paper I, Lemma 2.4: the structure sheaf of the actual literal binary Proj has H¹=0.
Transport the already proved actual retained-label degree-zero attaching line via the canonical
original hyperplane label iso and the actual pullback unit. This is only the acyclic middle
input for the true binary Euler cohomology calculation. -/
namespace EPIPaperI.OriginalBinaryStructureHOneZero
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.NativeAttachingBinaryHOneZero
open BiranII.NativeSchemeIsoPullbackCohomology
open BiranII.OriginalLabelledProjectiveSpace
open EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private abbrev J (K : Type u) [Field K] := Proj (EPIPaperISexticProj.grade K)
private abbrev O (K : Type u) [Field K] : (J K).Modules := SheafOfModules.unit (J K).ringCatSheaf

theorem original_binary_structure_HOne_zero (K : Type u) [Field K] :
    Subsingleton (Cohomology (O K) 1) := by
  let X := J K
  let P := Proj (attachingGrading K)
  let M : P.Modules := Proj.twistingSheaf (attachingGrading K) 0
  let e : P ≅ X := originalHyperplaneOrdinaryProjectiveIso K
  let _ : X.Over (Spec (CommRingCat.of K)) :=
    ⟨Proj.toSpecCoeff (R := K) (EPIPaperISexticProj.grade K)⟩
  let _ : P.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (attachingGrading K)⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of K)) :=
    ⟨labelled_projective_iso_over_ground K originalHyperplaneLabelEquiv⟩
  let eL : M ≅ (Scheme.Modules.pullback e.hom).obj (O K) :=
    (Proj.unitIsoTwistingSheafZero (attachingGrading K)).symm ≪≫ (pullbackUnitIso e.hom).symm
  let c := nativeSchemeIsoPullbackCohomologyEquiv K e (O K) M eL 1
  let _ : Subsingleton (Cohomology M 1) := actual_native_attaching_binary_HOne_zero K 0
  exact ⟨fun a b => c.symm.injective (Subsingleton.elim _ _)⟩

end
end EPIPaperI.OriginalBinaryStructureHOneZero
