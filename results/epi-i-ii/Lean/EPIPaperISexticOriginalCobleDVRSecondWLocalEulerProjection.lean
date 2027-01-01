import EPIPaperISexticOriginalCobleDVRSecondWOrderedBinaryReadback
import EPIPaperICobleStandardBinaryScalarProjection
import EPIPaperICobleStandardBinaryEulerChangeIso

/-! A genuine local projective Euler morphism on the original W.
Its coefficient scalar comes from the actual DVR family, through
the actual first affine center quotient. Its two coordinate opens
are the literal pullbacks of the Euler rows. No global gluing here. -/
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

def originalCobleDVRSecondCentreActualKRing (U : (Y K v).affineOpens) : K →+* D K v U :=
  (Ideal.Quotient.mk (I K v U)).comp
    ((originalCobleDVRSecondAffineCoeff K v U).comp (PowerSeries.C : K →+* PowerSeries K))

def originalCobleDVRSecondCentreActualToK (U : (Y K v).affineOpens) :
    Spec (CommRingCat.of (D K v U)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (originalCobleDVRSecondCentreActualKRing K v U))

private abbrev B := MvPolynomial.homogeneousSubmodule (Fin 2) K
private abbrev G (U : (Y K v).affineOpens) := MvPolynomial.homogeneousSubmodule (Fin 2) (D K v U)

def originalCobleDVRSecondW_localEulerProjection
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : D K v U) :
    pullback (j K v U) (p K v) ⟶ Proj (B K) :=
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  R.E.hom ≫ (standardBinaryEulerChangeIso (D K v U) δ).hom ≫ standardBinaryScalarProjection K (D K v U)

end EPIPaperISexticProj.E0AlgebraicSpecialization
