import BiranIIOriginalMovingScalarTower
import BiranIIOriginalFiniteTwoStageRationalFunctionField
import BiranIIOriginalFiniteSecondMarkedProjectiveFactorial

/-! An isolated rigid coordinate carrier over the raw actual scheme, ground morphism and blowdown to the original plane. This deliberately does not unfold the nested labelled blowups in the structure fields. Its original-surface inhabitant is constructed from the strict original rational-field and projective factoriality results. -/
namespace BiranII.OriginalMovingRigidCoordinateCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open BiranII.OriginalMovingScalarTower
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageRationalFunctionField
open BiranII.OriginalFiniteSecondMarkedProjectiveFactorial
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion
private abbrev B (k : Type u) [Field k] := MvPolynomial (Fin 2) k

structure NativeCoordinateData {k : Type u} [Field k]
    (X : Scheme.{u}) (π : X ⟶ Spec (CommRingCat.of k))
    (β : X ⟶ originalPlane k) where
  planeIntegral : IsIntegral (originalPlane k)
  surfaceIntegral : IsIntegral X
  proper : IsProper π
  noetherian : IsNoetherian X
  factorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)
  dominant : IsDominant β
  e :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : IsIntegral X := surfaceIntegral
    X.functionField ≃ₐ[k] FractionRing (B k)
  readback :
    let _ : (originalPlane k).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : IsIntegral (originalPlane k) := planeIntegral
    let _ : IsIntegral X := surfaceIntegral
    let _ : IsDominant β := dominant
    ∀ z : (originalPlane k).functionField, e (β.functionFieldMap z) =
      (parameterization k).functionFieldAlgEquivOfIsOpenImmersion
        originalParameterization_overCoefficients (FractionRing (B k)) z

abbrev CoordinateData {k : Type u} [Field k] [CharZero k]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ]
    (S : OriginalSurface k ι ρ) :=
  NativeCoordinateData S.X S.ground S.β

theorem actual_original_coordinate_data {k : Type u} [Field k] [CharZero k]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ]
    (S : OriginalSurface k ι ρ) : Nonempty (CoordinateData S) := by
  classical
  let _ : (originalPlane k).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩
  let _ : S.X.Over (Spec (CommRingCat.of k)) := ⟨S.ground⟩
  obtain ⟨hP,hX,hDom,e,hRead⟩ :=
    actual_original_twice_marked_rational_function_field S.p S.hp S.q S.hq S.hDistinct
  have geom := actual_original_finite_second_marked_projective_factorial S.p S.hp S.q S.hq S.hDistinct
  let _ : IsProper S.ground := geom.2.1
  have hNoeth : IsNoetherian S.X := isNoetherian_of_finiteType S.ground
  exact ⟨⟨hP,hX,geom.2.1,hNoeth,geom.2.2.2.2.1,hDom,e,hRead⟩⟩

end
end BiranII.OriginalMovingRigidCoordinateCore
