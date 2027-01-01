import BiranIIOriginalMovingRigidCoordinateCore
import BiranIIOriginalMovingScalarTower

/-! Actual labelled scalar step with the compact native coordinate
core on its SAME chosen target. Both marked Cartesian squares
and the actual scalar coefficient labels are retained. -/
namespace BiranII.OriginalMovingRigidScalarCoordinateStep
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


open BiranII.OriginalMovingRigidCoordinateCore
theorem actual_original_rigid_scalar_coordinate_step
    {k L : Type u} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ] (S : OriginalSurface k ι ρ) :
    ∃ (T : OriginalSurface L ι ρ) (a : OriginalScalarBridge S T) (b : T.Y ⟶ S.Y),
      T.p = (fun i => (algebraMap k L (S.p i).1,algebraMap k L (S.p i).2)) ∧
      (∀ i, IsPullback (T.q i) (Spec.map (CommRingCat.ofHom (algebraMap k L))) b (S.q i)) ∧
      IsPullback T.I.blowupToBase b a.planeProj S.I.blowupToBase ∧
      IsPullback T.J.blowupToBase a.surfaceProj b S.J.blowupToBase ∧
      Nonempty (CoordinateData T) := by
  obtain ⟨T,a,b,hLabels,hSecond,hFirstCart,hSecondCart⟩ :=
    actual_original_moving_scalar_step (L:=L) S
  exact ⟨T,a,b,hLabels,hSecond,hFirstCart,hSecondCart,actual_original_coordinate_data T⟩

end
end BiranII.OriginalMovingRigidScalarCoordinateStep
