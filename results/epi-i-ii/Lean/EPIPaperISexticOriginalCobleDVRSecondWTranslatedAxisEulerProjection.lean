import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerProjection
import EPIPaperICobleStandardBinaryAffineNormalize
import EPIPaperICobleStandardBinaryTranslatedReciprocalChange

/-! Actual local W projection on the original native first-family
affine with the translated polynomial Euler rows. The correction and
normalization units still belong to the true centre quotient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v
private abbrev W (U : (Y K v).affineOpens) := pullback (j K v U) (p K v)

private def shear (U : (Y K v).affineOpens) (reciprocal : Bool) (x shift : D K v U) :
    standardBinaryProj (D K v U) ≅ standardBinaryProj (D K v U) :=
  if reciprocal then standardBinaryTranslatedReciprocalChangeIso (D K v U) shift x
  else standardBinaryEulerChangeIso (D K v U) ((x+shift)^2)

private theorem shear_over (U : (Y K v).affineOpens) (reciprocal : Bool) (x shift : D K v U) :
    (shear K v U reciprocal x shift).hom ≫ standardBinaryProjection (D K v U) =
      standardBinaryProjection (D K v U) := by
  cases reciprocal
  · exact standardBinaryEulerChangeIso_over_coefficient (D K v U) ((x+shift)^2)
  · exact standardBinaryTranslatedReciprocalChangeIso_over_coefficient (D K v U) shift x

def originalCobleDVRSecondW_translatedAxisEulerTrivialization
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (a : (D K v U)ˣ) (c x shift : D K v U) (reciprocal : Bool) :
    W K v U ≅ standardBinaryProj (D K v U) :=
  R.E ≪≫ standardBinaryAffineNormalizeIso (D K v U) a c ≪≫ shear K v U reciprocal x shift

theorem originalCobleDVRSecondW_translatedAxisEulerTrivialization_over
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (a : (D K v U)ˣ) (c x shift : D K v U) (reciprocal : Bool) :
    (originalCobleDVRSecondW_translatedAxisEulerTrivialization K v U t s R a c x shift reciprocal).hom ≫
      standardBinaryProjection (D K v U) = pullback.fst (j K v U) (p K v) := by
  let N := (standardBinaryAffineNormalizeIso (D K v U) a c).hom
  let E := (shear K v U reciprocal x shift).hom
  let f := standardBinaryProjection (D K v U)
  change (R.E.hom ≫ N ≫ E) ≫ f = _
  calc
    _ = R.E.hom ≫ N ≫ E ≫ f := by simp only [Category.assoc]
    _ = R.E.hom ≫ N ≫ f :=
      congrArg (fun g => R.E.hom ≫ N ≫ g) (shear_over K v U reciprocal x shift)
    _ = R.E.hom ≫ f :=
      congrArg (fun g => R.E.hom ≫ g) (standardBinaryAffineNormalizeIso_over_coefficient (D K v U) a c)
    _ = _ := R.over

def originalCobleDVRSecondW_translatedAxisEulerProjection
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (a : (D K v U)ˣ) (c x shift : D K v U) (reciprocal : Bool) :
    W K v U ⟶ standardBinaryProj K :=
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  (originalCobleDVRSecondW_translatedAxisEulerTrivialization K v U t s R a c x shift reciprocal).hom ≫
    standardBinaryScalarProjection K (D K v U)

theorem originalCobleDVRSecondW_translatedAxisEulerProjection_cartesian
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (a : (D K v U)ˣ) (c x shift : D K v U) (reciprocal : Bool) :
    IsPullback (originalCobleDVRSecondW_translatedAxisEulerProjection K v U t s R a c x shift reciprocal)
      (pullback.fst (j K v U) (p K v)) (standardBinaryProjection K)
      (originalCobleDVRSecondCentreActualToK K v U) := by
  let A := D K v U
  let _ : Algebra K A := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  let H := originalCobleDVRSecondW_translatedAxisEulerTrivialization K v U t s R a c x shift reciprocal
  have hH := originalCobleDVRSecondW_translatedAxisEulerTrivialization_over K v U t s R a c x shift reciprocal
  exact (standardBinaryScalarProjection_cartesian K A).of_iso' H (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Category.comp_id _).symm (hH.trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
