import EPIPaperICobleSecondNativeReesFlatTransition
import Mathlib.RingTheory.RingHom.Flat

/-! Base change on the same Rees algebras, with an equality for the image ideal.
Used for both original marked surfaces and restriction of a native blowup chart. -/
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
universe u

theorem native_reesProjection_eq_coeff {A : Type u} [CommRing A] (I : Ideal A) :
    reesProjToBaseSpec I = Proj.toSpecCoeff (R := A) (reesAlgebra.grade I) := by
  have h : (reesAlgebra.gradeZeroEquiv I).toRingHom = algebraMap A (reesAlgebra.grade I 0) :=
    RingHom.ext (reesAlgebra.gradeZeroEquiv_apply I)
  exact congrArg (fun f : A →+* reesAlgebra.grade I 0 =>
    Proj.toSpecZero (reesAlgebra.grade I) ≫ Spec.map (CommRingCat.ofHom f)) h

theorem native_section_restriction_relevant {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) {I : Ideal A} {J : Ideal B} (h : I.map f = J) :
    HomogeneousIdeal.irrelevant (reesAlgebra.grade J) ≤ (HomogeneousIdeal.irrelevant
      (reesAlgebra.grade I)).map (nativeReesSectionGradedMap f h.le) := by
  subst J
  let _ : Algebra A B := f.toAlgebra
  exact nativeReesFlatTransition_relevant (B := B) I

theorem native_section_restriction_cartesian {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) {I : Ideal A} {J : Ideal B} (h : I.map f = J) (hf : f.Flat) :
    IsPullback (Proj.map (nativeReesSectionGradedMap f h.le) (native_section_restriction_relevant f h))
      (reesProjToBaseSpec J) (reesProjToBaseSpec I) (Spec.map (CommRingCat.ofHom f)) := by
  subst J
  let _ : Algebra A B := f.toAlgebra
  let _ : Module.Flat A B := hf
  rw [native_reesProjection_eq_coeff, native_reesProjection_eq_coeff]
  exact nativeReesFlatTransition_cartesian (B := B) I

end EPIPaperI.CobleSecondBlowupChart
