import EPIPaperISexticOriginalCobleDVRPlaneSexticActualOverlap
import EPIPaperISexticOriginalCobleDVRShiftedRadialPlaneSectionReadback

/-! Identifies the physical fixed homogeneous sextic on the actual moving X₀
chart with the very affine polynomial used in the shifted residual, not just
with a scalar multiple of a degree-six equation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry HomogeneousLocalization CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev R := MvPolynomial (Fin 3) (PowerSeries K)
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev X₀ := originalCobleDVRPlane_X₀ K
private abbrev c : Poly₂ K →+* Plane K :=
  MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)

private def movingX₀DehomLiteral : R K →+* Plane K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.cases (1 : Plane K) fun i : Fin 2 => MvPolynomial.X i)

private theorem movingX₀DehomLiteral_X₀ : movingX₀DehomLiteral K (X₀ K) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem originalCobleDVRPlaneFixedSextic_X₀_dehom_eval :
    originalCobleDVRPlaneDehom K (originalCobleDVRPlaneFixedSexticFraction K 0) =
      movingX₀DehomLiteral K (originalCobleDVRPlaneFixedHomogeneousSextic K) := by
  let e := movingX₀DehomLiteral K
  let z := originalCobleDVRPlaneFixedHomogeneousSextic K
  have h : IsUnit (e (X₀ K)) := (movingX₀DehomLiteral_X₀ K).symm ▸ isUnit_one
  have hu : h.unit = (1 : (Plane K)ˣ) :=
    Units.ext (h.unit_spec.trans (movingX₀DehomLiteral_X₀ K))
  change Away.lift (G K) e h (Away.mk (G K) (originalCobleDVRPlane_X₀_degree K) 6 z
    (originalCobleDVRPlaneFixedHomogeneousSextic_degree K)) = _
  rw [Away.lift_mk,hu,one_pow,inv_one,Units.val_one,mul_one]

theorem originalCobleDVRPlaneFixedSextic_X₀_dehom_original_equation :
    originalCobleDVRPlaneDehom K (originalCobleDVRPlaneFixedSexticFraction K 0) =
      c K (literalOriginalY0Equation K) := by
  rw [originalCobleDVRPlaneFixedSextic_X₀_dehom_eval, literalOriginalY0Equation_map K (c K)]
  let y : SexticPlanePoly K := planeY K 0
  let s : SexticPlanePoly K := planeY K 1
  let t : SexticPlanePoly K := planeY K 2
  have hF : literalSexticImplicitEquation K =
      s^2*t^4-62742241*y*s^5-y*t^5+64825464*y^2*s^3*t-2083136*y^3*s*t^2-5277319168*y^6 := rfl
  let f := (movingX₀DehomLiteral K).comp
    (MvPolynomial.map (σ := Fin 3) (PowerSeries.C : K →+* PowerSeries K))
  change f (literalSexticImplicitEquation K) = _
  have hy : f y = 1 := by
    change (movingX₀DehomLiteral K)
      ((MvPolynomial.map (σ := Fin 3) (PowerSeries.C : K →+* PowerSeries K)) (MvPolynomial.X 0)) = 1
    rw [MvPolynomial.map_X]
    exact movingX₀DehomLiteral_X₀ K
  have hs : f s = MvPolynomial.X (0 : Fin 2) := by
    change (movingX₀DehomLiteral K)
      ((MvPolynomial.map (σ := Fin 3) (PowerSeries.C : K →+* PowerSeries K)) (MvPolynomial.X 1)) =
      MvPolynomial.X (0 : Fin 2)
    rw [MvPolynomial.map_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have ht : f t = MvPolynomial.X (1 : Fin 2) := by
    change (movingX₀DehomLiteral K)
      ((MvPolynomial.map (σ := Fin 3) (PowerSeries.C : K →+* PowerSeries K)) (MvPolynomial.X 2)) =
      MvPolynomial.X (1 : Fin 2)
    rw [MvPolynomial.map_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  rw [hF]
  simp [map_mul,map_pow,map_sub,map_add,map_ofNat,hy,hs,ht,c,literalOriginalY0Scalar]

end EPIPaperISexticProj.E0AlgebraicSpecialization
