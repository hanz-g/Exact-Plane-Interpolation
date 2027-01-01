import EPIPaperISexticOriginalCobleDVRSecondWOrderedBinaryReadback

/-! The left (τ) chart of the chosen actual ordered native W pair
reads the standard chart through its specified polynomial ring
equivalences. The actual base, ratio and scheme arrow all use the
same ring map. This is the interface needed on the true common
localized τ-chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j (U : (Y K v).affineOpens) := originalCobleDVRSecondCenterAffineChart K v U
private abbrev q := originalCobleDVRSecondGlobalWToGamma K v
private abbrev H (U : (Y K v).affineOpens) := standardBinaryChartRing (D K v U) 0
private abbrev R (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s

def originalCobleDVRSecondWOrderedTauRingRead
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) (R₀ : R K v U t s) :
    H K v U →+* nativeExceptionalChartRing (I K v U) t :=
  R₀.e₀.symm.toRingHom.comp R₀.u₀.toRingHom

theorem originalCobleDVRSecondWOrderedTauRingRead_coeff
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) (R₀ : R K v U t s)
    (c : D K v U) :
    originalCobleDVRSecondWOrderedTauRingRead K v U t s R₀ (algebraMap (D K v U) (H K v U) c)=
      nativeExceptionalChartBase (I K v U) t c := by
  apply R₀.e₀.injective
  change R₀.e₀ (R₀.e₀.symm (R₀.u₀ (algebraMap (D K v U) (H K v U) c)))=
    R₀.e₀ (nativeExceptionalChartBase (I K v U) t c)
  exact (R₀.e₀.apply_symm_apply _).trans ((R₀.u₀C c).trans (R₀.e₀C c).symm)

theorem originalCobleDVRSecondWOrderedTauRingRead_ratio
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) (R₀ : R K v U t s) :
    originalCobleDVRSecondWOrderedTauRingRead K v U t s R₀
      (TauCeti.MvPolynomial.awayXRatio (R := D K v U) (0 : Fin 2) (1 : Fin 2)) =
      nativeExceptionalChartQuotient (I K v U) t (reesChartRatio (I K v U) t s) := by
  apply R₀.e₀.injective
  change R₀.e₀ (R₀.e₀.symm (R₀.u₀ (TauCeti.MvPolynomial.awayXRatio (R := D K v U) 0 1)))=_
  exact (R₀.e₀.apply_symm_apply _).trans (R₀.u₀X.trans R₀.e₀X.symm)

theorem originalCobleDVRSecondWOrderedTauRingRead_iso_hom
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) (R₀ : R K v U t s) :
    (exceptionalBinaryChartIso R₀.e₀ R₀.u₀).hom =
      Spec.map (CommRingCat.ofHom (originalCobleDVRSecondWOrderedTauRingRead K v U t s R₀)) := by
  change Spec.map (CommRingCat.ofHom R₀.e₀.symm.toRingHom)≫
      Spec.map (CommRingCat.ofHom R₀.u₀.toRingHom)=_
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

theorem originalCobleDVRSecondWOrderedTauRingRead_actual_chart
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) (R₀ : R K v U t s) :
    nativeExceptionalFibreChart (I K v U) t≫
      (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom≫R₀.E.hom =
    Spec.map (CommRingCat.ofHom (originalCobleDVRSecondWOrderedTauRingRead K v U t s R₀))≫
      standardBinaryChartArrow (D K v U) 0 :=
  R₀.left_eq.trans (congrArg (fun z => z≫standardBinaryChartArrow (D K v U) 0)
    (originalCobleDVRSecondWOrderedTauRingRead_iso_hom K v U t s R₀))

end EPIPaperISexticProj.E0AlgebraicSpecialization
