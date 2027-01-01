import EPIPaperISexticOriginalCobleDVRActualGammaASeamEulerGraph
import EPIPaperISexticOriginalCobleDVRActualGammaATranslatedSeamShear
import EPIPaperISexticOriginalCobleDVRSecondActualGammaSeamZeroRatio
import EPIPaperISexticOriginalCobleDVRSecondWLocalFiniteEulerPolynomialArrow

/-! The true original Γ_A closed seam has exactly the finite z=(y+1)²
arrow whenever the global Euler ruling has the already constructed
local restriction. No assumption about the old seam is made. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaATranslatedFrameUnitOpen K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev δ (A : D K) := originalCobleDVRActualGammaATranslatedFiniteEulerDelta K A
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)
theorem originalCobleDVRActualGammaATranslatedSeamEulerGraph_of_local_ruling
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K)
    (he : M e.toRingHom≫j K A=originalCobleGammaConormalAChart K)
    (p_z : OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K) ⟶ standardBinaryProj K)
    (hp : pullback.snd (j K A) (q K)≫p_z =
      originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R (δ K A)) :
    originalCobleGammaConormalAChart K≫s K≫p_z =
      M (originalCobleGammaATranslatedFiniteEulerSquareRead K)≫standardBinaryPolynomialChartArrow K 0 := by
  exact gammaA_localEuler_graph K (v K) (U K A) Q.t Q.s Q.R (δ K A) e he
    (originalCobleGammaATranslatedFiniteEulerSquareRead K)
    (originalCobleDVRActualGammaATranslatedSeamShear_exact K A e he)
    (originalCobleDVRSecondGammaSeam_is_zero_tau_over_g K (v K)
      (originalCobleDVRActualGammaATranslatedReferenceCentralPair K A Q) Q.R.e₁ Q.R.e₁C Q.R.e₁X) p_z hp

end EPIPaperISexticProj.E0AlgebraicSpecialization
