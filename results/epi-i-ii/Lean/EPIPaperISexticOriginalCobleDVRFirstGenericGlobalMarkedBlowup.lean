import EPIPaperISexticOriginalCobleDVRFirstGenericNativeRees
import EPIPaperISexticOriginalCobleDVRGenericProjectiveMarks

/-! The whole actual original first generic family is the canonical
base change along the true generic projective plane. Its marked
affine Rees arm is the same generic centre of the actual roster;
its second arm is the identity on the exact centre complement.
These are Cartesian local descriptions of this same whole object. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev p := originalCobleDVRGenericPlaneToDVR K
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev a := originalCobleDVRPlaneParameterization K
private abbrev aη := originalCobleDVRGenericPlaneParameterization K
private abbrev m := Spec.map (CommRingCat.ofHom (originalCobleDVRGenericAffineCoefficient K))
private abbrev c := Proj.toSpecCoeff (R := PowerSeries K) (originalCobleDVRPlaneGrading K)
private abbrev cη := Proj.toSpecCoeff (R := FractionRing (PowerSeries K))
  (MvPolynomial.homogeneousSubmodule (Fin 3) (FractionRing (PowerSeries K)))
private abbrev k := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))))

abbrev OriginalCobleDVRFirstGenericBlowup := pullback (π K v) (p K)
abbrev originalCobleDVRFirstGenericBlowupToFirst :
    OriginalCobleDVRFirstGenericBlowup K v ⟶ originalCobleDVRFirstGlued K v :=
  pullback.fst (π K v) (p K)
abbrev originalCobleDVRFirstGenericBlowupToPlane :
    OriginalCobleDVRFirstGenericBlowup K v ⟶ OriginalCobleDVRGenericPlane K :=
  pullback.snd (π K v) (p K)

theorem originalCobleDVRFirstGenericBlowup_coefficient_cartesian :
    IsPullback (originalCobleDVRFirstGenericBlowupToFirst K v)
      (originalCobleDVRFirstGenericBlowupToPlane K v≫cη K)
      (originalCobleDVRFirstCoefficientProjection K v) (k K) :=
  (IsPullback.of_hasPullback (π K v) (p K)).paste_vert (originalCobleDVRGenericPlane_cartesian K)

private abbrev j := originalCobleDVRFirstGenericBlowupToFirst K v
private abbrev g := originalCobleDVRFirstGenericBlowupToPlane K v
private abbrev eL := originalCobleDVRFirstGenericNativeLeft K v
private abbrev pL := originalCobleDVRFirstGenericLeftToAffine K v
private abbrev jL := originalCobleDVRFirstLeft K v

private theorem left_outer :
    IsPullback (pL K v) (eL K v≫jL K v) (m K≫a K) (π K v) :=
  (originalCobleDVRFirstGenericNativeLeft_cartesian K v).flip.paste_vert
    (originalCobleDVRFirstLeft_cartesian K v)

private theorem left_comm :
    (eL K v≫jL K v)≫π K v=(pL K v≫aη K)≫p K := by
  have h : (pL K v≫aη K)≫p K=pL K v≫(m K≫a K) :=
    (Category.assoc _ _ _).trans
      (congrArg (fun b => pL K v≫b) (originalCobleDVRGenericPlaneParameterization_over_DVR K))
  exact (left_outer K v).w.symm.trans h.symm

def originalCobleDVRFirstGenericBlowupLeft :
    OriginalCobleDVRFirstGenericLeftArm K v ⟶ OriginalCobleDVRFirstGenericBlowup K v :=
  pullback.lift (eL K v≫jL K v) (pL K v≫aη K) (left_comm K v)

theorem originalCobleDVRFirstGenericBlowupLeft_toFirst :
    originalCobleDVRFirstGenericBlowupLeft K v≫j K v=eL K v≫jL K v :=
  pullback.lift_fst _ _ _

theorem originalCobleDVRFirstGenericBlowupLeft_toPlane :
    originalCobleDVRFirstGenericBlowupLeft K v≫g K v=pL K v≫aη K :=
  pullback.lift_snd _ _ _

theorem originalCobleDVRFirstGenericBlowup_left_cartesian :
    IsPullback (pL K v) (originalCobleDVRFirstGenericBlowupLeft K v) (aη K) (g K v) := by
  let e := originalCobleDVRFirstGenericBlowupLeft K v
  have h : IsPullback (pL K v) (e≫j K v) (aη K≫p K) (π K v) := by
    rw [originalCobleDVRFirstGenericBlowupLeft_toFirst K v,
      originalCobleDVRGenericPlaneParameterization_over_DVR K]
    exact left_outer K v
  exact h.of_bot (originalCobleDVRFirstGenericBlowupLeft_toPlane K v).symm
    (IsPullback.of_hasPullback (π K v) (p K)).flip

private abbrev V := originalCobleDVROffCenter K v
abbrev originalCobleDVRFirstGenericCentreComplement : (OriginalCobleDVRGenericPlane K).Opens :=
  (p K) ⁻¹ᵁ V K v

theorem originalCobleDVRFirstGenericCentreComplement_eq :
    originalCobleDVRFirstGenericCentreComplement K v =
      (originalCobleDVRGenericProjectiveCenter K v).support.compl := by
  let I := originalCobleDVRProjectiveCenter K v
  exact (Scheme.IdealSheafData.compl_support_comap I (p K)).symm.trans
    (congrArg (fun J : (OriginalCobleDVRGenericPlane K).IdealSheafData => J.support.compl)
      (originalCobleDVRGenericProjectiveCenter_exact K v))

private abbrev Vη := originalCobleDVRFirstGenericCentreComplement K v
private abbrev r := morphismRestrict (p K) (V K v)
private abbrev jR := originalCobleDVRFirstRight K v
private theorem right_comm :
    (r K v≫jR K v)≫π K v=(Vη K v).ι≫p K := by
  have h : jR K v≫π K v=(V K v).ι :=
    (originalCobleDVRFirstRight_cartesian K v).w.symm.trans (Category.id_comp _)
  exact (Category.assoc _ _ _).trans ((congrArg (fun b => r K v≫b) h).trans
    (isPullback_morphismRestrict (p K) (V K v)).w)

def originalCobleDVRFirstGenericBlowupRight :
    (Vη K v).toScheme ⟶ OriginalCobleDVRFirstGenericBlowup K v :=
  pullback.lift (r K v≫jR K v) (Vη K v).ι (right_comm K v)

theorem originalCobleDVRFirstGenericBlowupRight_toFirst :
    originalCobleDVRFirstGenericBlowupRight K v≫j K v=r K v≫jR K v :=
  pullback.lift_fst _ _ _

theorem originalCobleDVRFirstGenericBlowupRight_toPlane :
    originalCobleDVRFirstGenericBlowupRight K v≫g K v=(Vη K v).ι :=
  pullback.lift_snd _ _ _

theorem originalCobleDVRFirstGenericBlowup_right_cartesian :
    IsPullback (𝟙 (Vη K v).toScheme) (originalCobleDVRFirstGenericBlowupRight K v)
      (Vη K v).ι (g K v) := by
  let e := originalCobleDVRFirstGenericBlowupRight K v
  have hId : IsPullback (𝟙 (Vη K v).toScheme) (r K v) (r K v) (𝟙 (V K v).toScheme) :=
    IsPullback.of_horiz_isIso ⟨(Category.id_comp (r K v)).trans (Category.comp_id (r K v)).symm⟩
  have hO : IsPullback (𝟙 (Vη K v).toScheme) (e≫j K v)
      ((Vη K v).ι≫p K) (π K v) := by
    rw [originalCobleDVRFirstGenericBlowupRight_toFirst K v,
      ← (isPullback_morphismRestrict (p K) (V K v)).w]
    exact hId.paste_vert (originalCobleDVRFirstRight_cartesian K v)
  have hw : (𝟙 (Vη K v).toScheme)≫(Vη K v).ι=e≫g K v :=
    (Category.id_comp _).trans (originalCobleDVRFirstGenericBlowupRight_toPlane K v).symm
  exact hO.of_bot hw (IsPullback.of_hasPullback (π K v) (p K)).flip

end EPIPaperISexticProj.E0AlgebraicSpecialization
