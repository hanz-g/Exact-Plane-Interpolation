import EPIPaperISexticOriginalCobleDVRSecondWOrderedTauRingRead
import EPIPaperISexticOriginalCobleDVRSecondGlobalWNativeChartRestriction
import EPIPaperISexticOriginalCobleDVRSecondNativeRestrictedIndex

/-! One literal common smaller τ-chart ring receives each actual larger
ordered binary chart ring. Constants and the true native ratio are
computed with the same physical restriction map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev H (U : (Y K v).affineOpens) := standardBinaryChartRing (D K v U) 0
private abbrev ρ {U V : (Y K v).affineOpens} (h : V≤U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom
variable {U V : (Y K v).affineOpens} (h : V≤U)
variable (t s : actualReesIndex (I K v U)) (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
variable (t' : actualReesIndex (I K v V)) (ht : ρ K v h t.val=t'.val)

abbrev originalCobleDVRSecondWOrderedCommonTauRingRead :
    H K v U →+* nativeExceptionalChartRing (I K v V) t' :=
  (originalCobleDVRSecondGlobalWNativeChartRestriction K v h t t' ht).comp
    (originalCobleDVRSecondWOrderedTauRingRead K v U t s R)

theorem originalCobleDVRSecondWOrderedCommonTauRingRead_coeff (c : D K v U) :
    originalCobleDVRSecondWOrderedCommonTauRingRead K v h t s R t' ht
      (algebraMap (D K v U) (H K v U) c) =
      nativeExceptionalChartBase (I K v V) t' (originalCobleDVRSecondNativeCentreRestriction K v h c) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective c
  let F := originalCobleDVRSecondGlobalWNativeChartRestriction K v h t t' ht
  change F (originalCobleDVRSecondWOrderedTauRingRead K v U t s R
    (algebraMap (D K v U) (H K v U) (Ideal.Quotient.mk (I K v U) a)))=_
  rw [originalCobleDVRSecondWOrderedTauRingRead_coeff,originalCobleDVRSecondNativeCentreRestriction_mk]
  exact nativeExceptionalChartRestriction_coeff (ρ K v h) (I K v U) (I K v V)
    (originalCobleDVRSecondCentre_restriction_eq K v h).le t t' ht a

theorem originalCobleDVRSecondWOrderedCommonTauRingRead_ratio
    (s' : actualReesIndex (I K v V)) (hs : ρ K v h s.val=s'.val) :
    originalCobleDVRSecondWOrderedCommonTauRingRead K v h t s R t' ht
      (TauCeti.MvPolynomial.awayXRatio (R := D K v U) (0 : Fin 2) (1 : Fin 2)) =
      nativeExceptionalChartQuotient (I K v V) t' (reesChartRatio (I K v V) t' s') := by
  let F := originalCobleDVRSecondGlobalWNativeChartRestriction K v h t t' ht
  change F (originalCobleDVRSecondWOrderedTauRingRead K v U t s R
    (TauCeti.MvPolynomial.awayXRatio (R := D K v U) 0 1))=_
  rw [originalCobleDVRSecondWOrderedTauRingRead_ratio]
  exact nativeExceptionalChartRestriction_ratio (ρ K v h) (I K v U) (I K v V)
    (originalCobleDVRSecondCentre_restriction_eq K v h).le t t' ht s s' hs

theorem originalCobleDVRSecondWOrderedCommonTauRingRead_K (c : K) :
    originalCobleDVRSecondWOrderedCommonTauRingRead K v h t s R t' ht
      (algebraMap (D K v U) (H K v U) (originalCobleDVRSecondCentreActualKRing K v U c)) =
      nativeExceptionalChartBase (I K v V) t' (originalCobleDVRSecondCentreActualKRing K v V c) :=
  (originalCobleDVRSecondWOrderedCommonTauRingRead_coeff K v h t s R t' ht _).trans
    (congrArg (nativeExceptionalChartBase (I K v V) t')
      (originalCobleDVRSecondNativeCentreRestriction_K K v h c))

end EPIPaperISexticProj.E0AlgebraicSpecialization
