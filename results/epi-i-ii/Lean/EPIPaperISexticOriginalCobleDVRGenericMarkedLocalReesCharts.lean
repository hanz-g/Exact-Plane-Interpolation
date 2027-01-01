import EPIPaperISexticOriginalCobleDVRFirstGenericGlobalMarkedBlowup
import EPIPaperISexticOriginalCobleDVRGenericMarkedSeparatorAlgebra

/-! Exact same generic first blowup restricted to the ten genuine
separator affines. Its native Rees charts use the actual selected
localized marked ideals, with the literal coefficient arrows. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev G := OriginalCobleDVRFirstGenericBlowup K v
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev A := MvPolynomial (Fin 2) (FractionRing (PowerSeries K))
private abbrev J := originalCobleDVRGenericMarkedCenter K v
private abbrev s (i : Fin 10) := originalCobleDVRGenericMarkedSeparator K v i
private abbrev B (i : Fin 10) := OriginalCobleDVRGenericMarkedLocalRing K v i
private abbrev I (i : Fin 10) := originalCobleDVRGenericMarkedLocalCentre K v i
private abbrev p := originalCobleDVRFirstGenericBlowupToPlane K v
private abbrev a := originalCobleDVRGenericPlaneParameterization K
private abbrev j := originalCobleDVRFirstGenericBlowupLeft K v
private abbrev loc (i : Fin 10) := Spec.map
   (CommRingCat.ofHom (algebraMap (A K) (B K v i)))

abbrev originalCobleDVRGenericMarkedLocalRingCategory (i : Fin 10) : CommRingCat.{u} :=
  CommRingCat.of (B K v i)

abbrev originalCobleDVRGenericMarkedLocalBaseArrow (i : Fin 10) :
    Spec (originalCobleDVRGenericMarkedLocalRingCategory K v i) ⟶ P K :=
  loc K v i≫a K

theorem originalCobleDVRGenericMarkedLocalBaseArrow_isOpenImmersion (i : Fin 10) :
    IsOpenImmersion (originalCobleDVRGenericMarkedLocalBaseArrow K v i) := by
  let _ : IsOpenImmersion (loc K v i) :=
    IsOpenImmersion.of_isLocalization (s K v i)
  let _ : IsOpenImmersion (a K) := originalCobleDVRGenericPlaneParameterization_isOpenImmersion K
  exact IsOpenImmersion.comp (loc K v i) (a K)

private theorem reesProjection_eq_coeff {C : Type u} [CommRing C] (I : Ideal C) :
    reesProjToBaseSpec I = Proj.toSpecCoeff (R := C) (reesAlgebra.grade I) := by
  have h : (reesAlgebra.gradeZeroEquiv I).toRingHom=algebraMap C (reesAlgebra.grade I 0) :=
    RingHom.ext (reesAlgebra.gradeZeroEquiv_apply I)
  exact congrArg (fun f : C →+* reesAlgebra.grade I 0 =>
    Proj.toSpecZero (reesAlgebra.grade I)≫Spec.map (CommRingCat.ofHom f)) h

abbrev originalCobleDVRGenericMarkedLocalReesTransition (i : Fin 10) :
    Proj (reesAlgebra.grade (I K v i)) ⟶ OriginalCobleDVRFirstGenericLeftArm K v :=
  nativeReesFlatTransition (B := B K v i) (J K v)

theorem originalCobleDVRGenericMarkedLocalReesTransition_cartesian (i : Fin 10) :
    IsPullback (originalCobleDVRGenericMarkedLocalReesTransition K v i)
      (Proj.toSpecCoeff (R := B K v i) (reesAlgebra.grade (I K v i)))
      (originalCobleDVRFirstGenericLeftToAffine K v) (loc K v i) := by
  let _ : Module.Flat (A K) (B K v i) := IsLocalization.flat (B K v i) (Submonoid.powers (s K v i))
  change IsPullback (nativeReesFlatTransition (B := B K v i) (J K v))
    (Proj.toSpecCoeff (R := B K v i) (reesAlgebra.grade (I K v i)))
    (reesProjToBaseSpec (J K v)) (loc K v i)
  rw [reesProjection_eq_coeff]
  exact nativeReesFlatTransition_cartesian (B := B K v i) (J K v)

abbrev originalCobleDVRGenericMarkedLocalReesArrow (i : Fin 10) :
    Proj (reesAlgebra.grade (I K v i)) ⟶ G K v :=
  originalCobleDVRGenericMarkedLocalReesTransition K v i≫j K v

theorem originalCobleDVRGenericMarkedLocalRees_cartesian (i : Fin 10) :
    IsPullback (Proj.toSpecCoeff (R := B K v i) (reesAlgebra.grade (I K v i)))
      (originalCobleDVRGenericMarkedLocalReesArrow K v i)
      (originalCobleDVRGenericMarkedLocalBaseArrow K v i) (p K v) :=
  (originalCobleDVRGenericMarkedLocalReesTransition_cartesian K v i).flip.paste_vert
    (originalCobleDVRFirstGenericBlowup_left_cartesian K v)

theorem originalCobleDVRGenericMarkedLocalReesArrow_isOpenImmersion (i : Fin 10) :
    IsOpenImmersion (originalCobleDVRGenericMarkedLocalReesArrow K v i) :=
  MorphismProperty.of_isPullback (originalCobleDVRGenericMarkedLocalRees_cartesian K v i)
    (originalCobleDVRGenericMarkedLocalBaseArrow_isOpenImmersion K v i)

end EPIPaperISexticProj.E0AlgebraicSpecialization
