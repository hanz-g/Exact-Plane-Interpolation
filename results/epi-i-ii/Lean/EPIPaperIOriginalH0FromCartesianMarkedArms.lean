import EPIPaperIOriginalX0PulledHomogeneous
import EPIPaperIOriginalCartesianMarkedArms
import EPIPaperIOriginalNativeOffOpenUnit
import EPIPaperIOriginalX0StructureTopFromSquare
import EPIPaperIOriginalX0NativePullbackSectionsBijective
import EPIPaperIActualOriginalTenCenterProjectiveSupportCover
import EPISchemeModuleSectionsTwoOpenDescent
import EPIFoundationAOriginalPolynomialTwistingGlobalSurjectivity

/-! Recover all native upstairs sections from the original degree-D forms
using the two actual Cartesian arms and their intersection.
No basis or arbitrary subopen comparison on the left is needed. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalH0FromCartesianMarkedArms

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalX0PulledSectionNaturality EPIPaperI.OriginalChartZeroAffineReesConsumer
open EPIPaperI.OriginalCartesianMarkedArms EPIPaperI.OriginalNativeOffOpenUnit
open EPIPaperI.OriginalX0StructureTopFromSquare
open EPIPaperI.OriginalX0NativePullbackSectionsBijective


universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_pulledHomogeneous_surjective_from_named_cartesian_arms
    {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ originalPlane K) (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker)
    (j : affineRees (fun i => (a i, b i)) ⟶ Y)
    (hLeft : IsPullback (affineπ (fun i => (a i, b i)) ≫ (originalX₀ChartIso K).inv)
      j (originalOpen K).ι π)
    (k : (show (originalPlane K).Opens from I.support.compl).toScheme ⟶ Y)
    (hRight : IsPullback (𝟙 (show (originalPlane K).Opens from I.support.compl).toScheme) k (show (originalPlane K).Opens from I.support.compl).ι π)
    (D : ℕ) :
    Function.Surjective (fun F : grade K D => pulledHomogeneous π D F.val F.property) := by
  let p : Fin 10 → K × K := fun i => (a i, b i)
  let U₀ := originalOpen K
  let V : (originalPlane K).Opens := I.support.compl
  let L := twist (K := K) D
  let M := pulledTwist π D
  let η := (pullbackPushforwardAdjunction π).unit.app L
  have hCov : U₀ ⊔ V = ⊤ := originalTen_X₀_sup_centerComplement a b I hI
  obtain ⟨e, _, hπ⟩ := original_marked_chart_over_plane_from_cartesian π p j hLeft
  have hOff := original_off_restriction_isIso_from_cartesian π V k hRight
  have hU : Function.Bijective (pullAt π D U₀) :=
    original_pullAt_bijective_on_X₀_subopen π D U₀ le_rfl
      (original_structure_app_isIso_on_whole_X₀_from_marked_square π p e hπ)
  have hV : Function.Bijective (pullAt π D V) :=
    native_pullback_unit_app_bijective_on_isomorphic_open π V hOff L V le_rfl
  have hUV : Function.Bijective (pullAt π D (U₀ ⊓ V)) :=
    native_pullback_unit_app_bijective_on_isomorphic_open π V hOff L (U₀ ⊓ V) inf_le_right
  have hUnion : Function.Surjective (η.app (U₀ ⊔ V)) :=
    EPI.SchemeModuleSectionsTwoOpenDescent.app_surjective_on_union η U₀ V hU.2 hV.2 hUV.1
  let T : (originalPlane K).Opens := ⊤
  have hη : Function.Surjective (pullAt π D T) :=
    Eq.mp (congrArg (fun A : (originalPlane K).Opens => Function.Surjective (η.app A)) hCov) hUnion
  have htop : (⊤ : Y.Opens) = π ⁻¹ᵁ T := (Scheme.Hom.preimage_top π).symm
  let r : (⊤ : Y.Opens) ⟶ π ⁻¹ᵁ T := eqToHom htop
  let _ : IsIso r := (inferInstance : IsIso (eqToHom htop))
  have hr : Function.Surjective (M.presheaf.map r.op) :=
    (ConcreteCategory.bijective_of_isIso (M.presheaf.map r.op)).2
  have hGlobal : Function.Surjective (pullAtTop π D) := by
    have heq : pullAtTop π D = fun s => M.presheaf.map r.op (pullAt π D T s) := by
      funext s
      let jT : (⊤ : Y.Opens) ⟶ π ⁻¹ᵁ T := homOfLE htop.le
      change M.presheaf.map jT.op (pullAt π D T s) = _
      rw [Subsingleton.elim jT r]
    rw [heq]
    exact hr.comp hη
  exact hGlobal.comp (EPIFoundationA.OriginalPolynomialTwisting.globalToTwistingSheaf_surjective K D)

end EPIPaperI.OriginalH0FromCartesianMarkedArms
