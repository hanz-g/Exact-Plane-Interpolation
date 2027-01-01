import EPIPaperICriticalOriginalProperRelativeTwistH0Descent
import EPIPaperICriticalOriginalProperRelativeX0TwistUnit
import EPIPaperICriticalOriginalProperAmbientH0FatPointJets

/-! All ambient sections on the true proper full-DVR family descend
uniquely. No hypothesis supplies left unit invertibility or ambient
surjectivity: the already proved actual branch and two-open gluing
provide them. This says nothing about marked jet rank. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperRelativeAmbientNativeH0Bijective
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeTwistH0Descent
open EPIPaperI.CriticalOriginalProperRelativeX0TwistUnit
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.OriginalNativeOffOpenUnit

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_proper_relative_ambient_twist_pullAtTop_bijective (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (D : ℕ) :
    Function.Bijective (actualRelativePullAtTop p hp D) := by
  let X := OriginalProperPlane k
  let Y := originalRelativeTwoOpenGlued p hp
  let π := originalRelativeTwoOpenProjection p hp
  let U := XZeroOpen (Base k)
  let V := originalProjectiveComplement p
  let L := actualRelativeTwist k D
  let M := (Scheme.Modules.pullback π).obj L
  let Q := (Scheme.Modules.pushforward π).obj M
  let η : L ⟶ Q := (pullbackPushforwardAdjunction π).unit.app L
  have hU : IsIso (η.app U) := original_proper_relative_X0_twist_unit_isIso p hp D
  let _ : IsIso (η.app U) := hU
  have hUi : Function.Bijective (η.app U) := ConcreteCategory.bijective_of_isIso (η.app U)
  have hVi : Function.Bijective (η.app V) :=
    native_pullback_unit_app_bijective_on_isomorphic_open π V
      (original_proper_relative_off_restriction_isIso p hp) L V le_rfl
  have hη : Function.Injective (η.app ⊤) := by
    intro s t hst
    let r (A : X.Opens) : A ⟶ (⊤ : X.Opens) := homOfLE le_top
    have compare (A : X.Opens) (hA : Function.Injective (η.app A)) :
        L.presheaf.map (r A).op s = L.presheaf.map (r A).op t := by
      have hnat := η.mapPresheaf.naturality (r A).op
      apply hA
      exact (ConcreteCategory.congr_hom hnat s).trans
        ((congrArg (Q.presheaf.map (r A).op).hom hst).trans (ConcreteCategory.congr_hom hnat t).symm)
    exact TopCat.Sheaf.eq_of_locally_eq₂
      (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (TopCat.of X))
      (r U) (r V) (original_projective_two_opens_cover p).ge s t
      (compare U hUi.injective) (compare V hVi.injective)
  let r : (⊤ : Y.Opens) ⟶ π ⁻¹ᵁ ⊤ := homOfLE (Scheme.Hom.preimage_top π).ge
  have hr : r = eqToHom (Scheme.Hom.preimage_top π).symm := Subsingleton.elim _ _
  let _ : IsIso (M.presheaf.map r.op) := by
    rw [hr, eqToHom_op]
    infer_instance
  have hcomp : Function.Injective (actualRelativePullAtTop p hp D) :=
    (ConcreteCategory.bijective_of_isIso (M.presheaf.map r.op)).injective.comp hη
  exact ⟨hcomp, original_proper_relative_twist_H0_descent_of_actual_X0 p hp D hUi.surjective⟩

theorem original_proper_relative_ambient_homogeneous_bijective (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (D : ℕ) :
    Function.Bijective (fun H : planeGrading (Base k) D =>
      actualRelativePullAtTop p hp D
        (Proj.toTwistingSheaf (planeGrading (Base k)) rfl ⊤ H)) :=
  (original_proper_relative_ambient_twist_pullAtTop_bijective p hp D).comp
    (originalAmbientFormsEquiv (Base k) D).bijective

end
end EPIPaperI.CriticalOriginalProperRelativeAmbientNativeH0Bijective
