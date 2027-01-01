import BiranIIOriginalMovingSurface
import BiranIINativeRigidOriginalScalarBridge

/-! Construct the actual labelled scalar step on the same original two-stage blowup. The rigid
scalar bridge is built from the actual marked scalar extension and exact native open pullback.
No independent scalar surface or chart is substituted. -/
namespace BiranII.OriginalMovingScalarTower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.ActualPolynomialProjectiveBaseChange
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalPlaneMarkedFieldBaseChange
open BiranII.OriginalFiniteTwoStageMarkedScalarExtension
open BiranII.OriginalAffineFactorOpen
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

abbrev OriginalScalarBridge
    {k L : Type u} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ]
    (S : OriginalSurface k ι ρ) (T : OriginalSurface L ι ρ) :=
  ScalarBridge (k:=k) (L:=L) S.β T.β S.ground T.ground S.U T.U

theorem actual_original_moving_scalar_step
    {k L : Type u} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ] (S : OriginalSurface k ι ρ) :
    ∃ (T : OriginalSurface L ι ρ) (a : OriginalScalarBridge S T)
        (b : T.Y ⟶ S.Y),
      T.p = (fun i => (algebraMap k L (S.p i).1,algebraMap k L (S.p i).2)) ∧
      (∀ i, IsPullback (T.q i) (Spec.map (CommRingCat.ofHom (algebraMap k L))) b (S.q i)) ∧
      IsPullback T.I.blowupToBase b a.planeProj S.I.blowupToBase ∧
      IsPullback T.J.blowupToBase a.surfaceProj b S.J.blowupToBase := by
  let p' : ι → L × L := fun i => (algebraMap k L (S.p i).1,algebraMap k L (S.p i).2)
  let e := nativePolynomialProjectiveScalarProjection (Fin 3) k L
  obtain ⟨hp',hI,HB,_HY,q',hQ,hDistinct,hJ,HJ,HX,_,_⟩ :=
    actual_original_two_stage_marked_scalar_extension (L := L) S.p S.hp S.q S.hq S.hDistinct
  let T : OriginalSurface L ι ρ := ⟨p',hp',q',fun i => (hQ i).2.1,hDistinct⟩
  let b : T.Y ⟶ S.Y := S.I.blowupMapOfEq hI
  let c : T.X ⟶ S.X := S.J.blowupMapOfEq hJ
  have hβ : c ≫ S.β = T.β ≫ e := by
    change c ≫ (S.J.blowupToBase ≫ S.I.blowupToBase) =
      (T.J.blowupToBase ≫ T.I.blowupToBase) ≫ e
    rw [← Category.assoc,← HJ.w,Category.assoc,← HB.w,← Category.assoc]
  have hPC : IsPullback e (Proj.toSpecCoeff (grade L)) (Proj.toSpecCoeff (grade k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    actual_native_polynomial_projective_scalar_cartesian (Fin 3) k L
  have hChart : parameterization L ≫ e =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k L) :
        MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) L)) ≫ parameterization k :=
    actual_original_Xzero_scalar_parameterization k L
  have hU : T.U = c ⁻¹ᵁ S.U :=
    actual_original_off_both_centres_affine_open_scalar_preimage k L S.I T.I hI S.J T.J hJ
  let a : OriginalScalarBridge S T := ⟨e,c,hPC,HX,hβ,hChart,hU⟩
  exact ⟨T,a,b,rfl,fun i => (hQ i).1,HB,HJ⟩


end
end BiranII.OriginalMovingScalarTower
