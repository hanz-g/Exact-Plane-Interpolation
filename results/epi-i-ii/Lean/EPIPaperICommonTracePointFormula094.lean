import EPIPaperICommonNefPlaneTower093
import TauCeti.AlgebraicGeometry.Blowup.Point.Ramification
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Ramification

/-! I 2.6. The canonical class on a tower of regular point blowups. -/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open TauCeti.AlgebraicGeometry.BlowupTower
open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]

section
/-! Paper I, Proposition 2.6. Point blowup formula for the actual canonical bundle. -/
variable [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))] (I : X.IdealSheafData)
  [I.blowup.Over (Spec (.of K))] [I.blowupToBase.IsOver (Spec (.of K))]
  [SmoothOfRelativeDimension 2 (I.blowup ↘ Spec (.of K))]

/-- For a single point the determinant of the cotangent map cuts
out the exceptional Cartier divisor, including its multiplicity. -/
theorem canonical_step
    (b : haveI := SmoothOfRelativeDimension.smooth 2 (I.blowup ↘ Spec (.of K))
      ramificationIdealSheaf K I.blowupToBase = I.comap I.blowupToBase) :
    mk (I.blowup.canonicalBundle K 2) =
      LineBundleClass.pullback I.blowupToBase (mk (X.canonicalBundle K 2)) *
        I.blowupExceptionalClass := by
  have a := mk_canonicalBundle_eq_pullback_mul_inv_ramification K I.blowupToBase 2
  rw [b] at a
  exact a I.isEffectiveCartier_comap_blowupToBase
end

section
/-! Paper I, Proposition 2.6. Canonical class on a tower with arbitrary infinitely near centres. -/
variable [IsAlgClosed K] [X.IsProjectiveOver K] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
  {n : ℕ} {Z : Scheme.{u}} (L : LineBundleClass X)
  (hL : mk (X.canonicalBundle K 2) = L ^ (-3:ℤ))
  {T : BlowupTower X n Z} (hT : IsRegularPointTower X T)
include hL hT

/-- Total transforms give the class of the bundle of top forms,
also when later centres lie on earlier exceptional curves. -/
theorem canonical_tower :
    ∃ _ : Z.Over (Spec (.of K)), T.toBase.IsOver (Spec (.of K)) ∧
      Z.IsProjectiveOver K ∧ ∃ _ : SmoothOfRelativeDimension 2 (Z ↘ Spec (.of K)),
        mk (Z.canonicalBundle K 2) = totalClass L T (-3) (fun _ => -1) := by
  induction hT with
  | nil =>
    exact ⟨inferInstance, ⟨Category.id_comp _⟩, inferInstance, inferInstance, hL⟩
  | @snoc n Y S _ p hp _ hdim ih =>
    obtain ⟨ov,ho,hj,hs,h⟩ := ih
    have := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of K))
    have : AlgebraicGeometry.IsNoetherian Y :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (Y ↘ Spec (.of K))
    have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (Y ↘ Spec (.of K))
    let I := vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)
    let : I.blowup.Over (Spec (.of K)) := ⟨I.blowupToBase ≫ Y ↘ Spec (.of K)⟩
    have : I.blowupToBase.IsOver (Spec (.of K)) := ⟨rfl⟩
    have st : SmoothOfRelativeDimension 2 (I.blowup ↘ Spec (.of K)) := next_smooth K hp
    refine ⟨inferInstance,⟨?_⟩,I.isProjectiveOver_blowup K,st,?_⟩
    · rw [toBase_snoc,Category.assoc,comp_over S.toBase (Spec (.of K))]
      rfl
    have w := canonical_step (K:=K) I
      (ramificationIdealSheaf_blowupToBase_vanishingIdeal_closure_singleton K hp hdim)
    rw [w,h,totalClass_step,neg_neg,zpow_one]
end

end
end EPI.Incidence.SurfaceTrace
