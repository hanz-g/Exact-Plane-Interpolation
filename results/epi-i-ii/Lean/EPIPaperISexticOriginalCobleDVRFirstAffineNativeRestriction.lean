import EPIPaperISexticOriginalCobleDVRFirstAffineSexticOverlap
import EPIPaperISexticOriginalCobleDVRSecondOriginalAffineReesTransition

/-! Restrict the literal fixed first-family sextic, plane coordinate ratio
and the original coefficient τ to a smaller actual affine. Every
restriction is the actual scheme presheaf restriction, so the common
native conormal comparison uses the same ring. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev P := originalCobleDVRPlane K
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev d (i : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K)
  (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))

theorem originalCobleDVRFirstAffine_fixed_sextic_actual_restriction
    {U V : (Y K v).affineOpens} (h : V≤U) (i : Fin 3) (W : (P K).Opens)
    (hi : W≤d K i) (hU : U.val≤(π K v) ⁻¹ᵁ W) :
    originalCobleDVRSecondAffineRestriction K v h
      (originalCobleDVRFirstFixedSexticOnAffine K v i U W hi hU) =
      originalCobleDVRFirstFixedSexticOnAffine K v i V W hi ((show V.val≤U.val from h).trans hU) := by
  let s := originalCobleDVRPlaneSexticOnActualSubopen K i W hi
  exact ConcreteCategory.congr_hom ((π K v).appLE_map hU (homOfLE (show V.val≤U.val from h)).op) s

theorem originalCobleDVRFirstAffine_fixed_ratio_actual_restriction
    {U V : (Y K v).affineOpens} (h : V≤U) (i j : Fin 3) (W : (P K).Opens)
    (hj : W≤d K j) (hU : U.val≤(π K v) ⁻¹ᵁ W) :
    originalCobleDVRSecondAffineRestriction K v h
      (originalCobleDVRFirstAffineFixedSexticRatio K v i j U W hj hU) =
      originalCobleDVRFirstAffineFixedSexticRatio K v i j V W hj ((show V.val≤U.val from h).trans hU) := by
  let s := originalCobleDVRPlaneRatioOnActualSubopen K j i W hj
  exact ConcreteCategory.congr_hom ((π K v).appLE_map hU (homOfLE (show V.val≤U.val from h)).op) s

theorem originalCobleDVRSecondAffineTau_actual_restriction
    {U V : (Y K v).affineOpens} (h : V≤U) :
    originalCobleDVRSecondAffineRestriction K v h (originalCobleDVRSecondAffineTau K v U) =
      originalCobleDVRSecondAffineTau K v V := by
  let p := originalCobleDVRFirstCoefficientProjection K v
  let s := (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv (PowerSeries.X : PowerSeries K)
  exact ConcreteCategory.congr_hom (p.appLE_map (le_top : U.val≤p⁻¹ᵁ ⊤) (homOfLE (show V.val≤U.val from h)).op) s

end EPIPaperISexticProj.E0AlgebraicSpecialization
