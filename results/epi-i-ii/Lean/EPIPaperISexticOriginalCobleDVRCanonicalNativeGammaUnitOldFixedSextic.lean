import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitFixedSexticRead

/-! On the literal relative X0 native unit-cut affine, reduction of the
native coefficient of F is the actual old plane pullback of F/X0^6.
The same t and localization f are retained; no Euler-frame-dependent
record appears in this small coefficient identity. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees HomogeneousLocalization BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev B (t : actualReesIndex (J K v)) :=
  Away (reesAlgebra.grade (J K v)) (originalCobleDVRSelectedReesDenominator K v t 1)
private abbrev U (t : actualReesIndex (J K v)) (d : B K v t) :=
  originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t d
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H := EPIPaperI.ActualPlaneChartZero.grade K
private abbrev X := originalCobleDVRPlane_X₀ K
private abbrev P := Proj.basicOpen (G K) (X K)
private abbrev P₀ := Proj.basicOpen (H K) ((originalCobleDVRPlaneGradedCut K) (X K))
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev π₀ := originalCobleGluedOldProjection K
private abbrev F := (MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K))
  (literalOriginalY0Equation K)
private abbrev a := originalCobleDVRPlaneFixedSexticFraction K 0
private abbrev f := Proj.awayToSection (G K) (X K) (a K)
private abbrev f₀ := Proj.awayToSection (H K) ((originalCobleDVRPlaneGradedCut K) (X K))
  (originalCobleDVRPlaneOldSexticAfterExactCut K 0)

def originalCobleDVRCanonicalNativeGammaUnitOldFixedSextic
    (t : actualReesIndex (J K v)) (d : B K v t)
    (hU : (U K v t d).val≤(π K v)⁻¹ᵁ P K) :
    Γ(OriginalCobleGluedOldArm K,(originalCobleDVRSecondAffineOldOpen K v (U K v t d)).val) :=
  (π₀ K).appLE (P₀ K) (originalCobleDVRSecondAffineOldOpen K v (U K v t d)).val
    (originalCobleDVRFirstAffine_fixed_sextic_old_preimage K v 0 (U K v t d) hU) (f₀ K)

theorem originalCobleDVRCanonicalNativeGammaUnitOldFixedSextic_read
    (t : actualReesIndex (J K v)) (d : B K v t)
    (hU : (U K v t d).val≤(π K v)⁻¹ᵁ P K) :
    originalCobleDVRSecondAffineReduction K v (U K v t d)
      (originalCobleDVRCanonicalNativeGammaUnitPlaneCoeff K v t d (F K)) =
      originalCobleDVRCanonicalNativeGammaUnitOldFixedSextic K v t d hU := by
  let U₀ := U K v t d
  let e := originalCobleDVRCanonicalNativeGammaUnitPlaneCoeff K v t d
  let ρ := originalCobleDVRSecondAffineReduction K v U₀
  let p := (π K v).appLE (P K) U₀.val hU
  have hRead : p (f K) = e (originalCobleDVRPlaneDehom K (a K)) :=
    ConcreteCategory.congr_hom (originalCobleDVRCanonicalNativeGammaUnitOpen_X0_section_read K v t d hU) (a K)
  have hF : p (f K) = e (F K) :=
    hRead.trans (congrArg e (originalCobleDVRPlaneFixedSextic_X₀_dehom_original_equation K))
  have hOld := originalCobleDVRFirstAffine_fixed_sextic_old_preimage K v 0 U₀ hU
  exact (congrArg ρ hF).symm.trans
    (originalCobleDVRFirstAffine_fixed_sextic_actual_old_reduction K v 0 U₀ hU hOld)

end EPIPaperISexticProj.E0AlgebraicSpecialization
