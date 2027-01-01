import EPIPaperICriticalProperRelativeGlue
import EPIPaperICriticalOriginalProjectiveGlobalForms
import EPISchemeModuleSectionsTwoOpenDescent
import EPIPaperIOriginalNativeOffOpenUnit

/-! Actual full-DVR pullback H⁰ descent on the two original glued arms.
Only the left native module-unit comparison remains an explicit input.
This does not assert weighted Cartier H⁰ or jet surjectivity. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperRelativeTwistH0Descent

open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProjectiveGlobalForms
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.OriginalNativeOffOpenUnit

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev actualRelativeTwist (k : Type u) [Field k] (D : ℕ) :=
  Proj.twistingSheaf (planeGrading (Base k)) (D : ℤ)

theorem original_proper_relative_off_restriction_isIso (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    IsIso ((originalRelativeTwoOpenProjection p hp).resLE (originalProjectiveComplement p)
      ((originalRelativeTwoOpenProjection p hp) ⁻¹ᵁ originalProjectiveComplement p) le_rfl) := by
  let π := originalRelativeTwoOpenProjection p hp
  let V := originalProjectiveComplement p
  let h := originalRelativeTwoOpen_right_cartesian p hp
  let h₀ := isPullback_morphismRestrict π V
  let e := h₀.isoPullback ≪≫ h.isoPullback.symm
  have hIso : e.hom ≫ 𝟙 V.toScheme = morphismRestrict π V := by
    change (h₀.isoPullback.hom ≫ h.isoPullback.inv) ≫ 𝟙 V.toScheme = _
    rw [Category.assoc, h.isoPullback_inv_fst]
    exact h₀.isoPullback_hom_fst
  rw [Scheme.Hom.resLE_eq_morphismRestrict, ← hIso]
  infer_instance

abbrev actualRelativePullAtTop (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (D : ℕ)
    (s : Γ(actualRelativeTwist k D, ⊤)) :
    Γ((Scheme.Modules.pullback (originalRelativeTwoOpenProjection p hp)).obj
      (actualRelativeTwist k D), ⊤) :=
  let π := originalRelativeTwoOpenProjection p hp
  let M := (Scheme.Modules.pullback π).obj (actualRelativeTwist k D)
  let r : (⊤ : (originalRelativeTwoOpenGlued p hp).Opens) ⟶ π ⁻¹ᵁ ⊤ :=
    homOfLE (Scheme.Hom.preimage_top π).ge
  M.presheaf.map r.op (((pullbackPushforwardAdjunction π).unit.app (actualRelativeTwist k D)).app ⊤ s)

theorem original_proper_relative_twist_H0_descent_of_actual_X0 (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (D : ℕ)
    (hX0 : Function.Surjective
      (((pullbackPushforwardAdjunction (originalRelativeTwoOpenProjection p hp)).unit.app
        (actualRelativeTwist k D)).app (XZeroOpen (Base k)))) :
    Function.Surjective (actualRelativePullAtTop p hp D) := by
  let π := originalRelativeTwoOpenProjection p hp
  let U := XZeroOpen (Base k)
  let V := originalProjectiveComplement p
  let L := actualRelativeTwist k D
  let M := (Scheme.Modules.pullback π).obj L
  let η := (pullbackPushforwardAdjunction π).unit.app L
  have hOff := original_proper_relative_off_restriction_isIso p hp
  have hV : Function.Bijective (η.app V) :=
    native_pullback_unit_app_bijective_on_isomorphic_open π V hOff L V le_rfl
  have hUV : Function.Bijective (η.app (U ⊓ V)) :=
    native_pullback_unit_app_bijective_on_isomorphic_open π V hOff L (U ⊓ V) inf_le_right
  have hUnion : Function.Surjective (η.app (U ⊔ V)) :=
    EPI.SchemeModuleSectionsTwoOpenDescent.app_surjective_on_union η U V hX0 hV.2 hUV.1
  have hη : Function.Surjective (η.app ⊤) :=
    Eq.mp (congrArg (fun A : (OriginalProperPlane k).Opens ↦ Function.Surjective (η.app A))
      (original_projective_two_opens_cover p)) hUnion
  let r : (⊤ : (originalRelativeTwoOpenGlued p hp).Opens) ⟶ π ⁻¹ᵁ ⊤ :=
    homOfLE (Scheme.Hom.preimage_top π).ge
  have hr : r = eqToHom (Scheme.Hom.preimage_top π).symm := Subsingleton.elim _ _
  let _ : IsIso r := by
    rw [hr]
    infer_instance
  have hRes : Function.Surjective (M.presheaf.map r.op) :=
    (ConcreteCategory.bijective_of_isIso (M.presheaf.map r.op)).2
  exact hRes.comp hη

theorem original_proper_relative_homogeneous_H0_descent_of_actual_X0 (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (D : ℕ)
    (hX0 : Function.Surjective
      (((pullbackPushforwardAdjunction (originalRelativeTwoOpenProjection p hp)).unit.app
        (actualRelativeTwist k D)).app (XZeroOpen (Base k)))) :
    Function.Surjective (fun F : planeGrading (Base k) D ↦
      actualRelativePullAtTop p hp D (Proj.toTwistingSheaf (planeGrading (Base k))
        (rfl : (D : ℤ) = D) ⊤ F)) :=
  (original_proper_relative_twist_H0_descent_of_actual_X0 p hp D hX0).comp
    (original_projective_twisting_section_surjective (Base k) D)

end
end EPIPaperI.CriticalOriginalProperRelativeTwistH0Descent
