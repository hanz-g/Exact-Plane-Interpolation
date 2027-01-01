import BiranIIActualOriginalDisjointOuterMarkedSignedClasses
import BiranIIActualOriginalOrdinaryTotalTransformHZero
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-! The actual signed outer Picard class and the same combined ordinary marked plane have
identical zeroth Betti number. This leaf uses one actual e from the all-signed class transport,
native cohomology invariance, and the exact polynomial readback. There is no new hypothesis on
the outer section rank. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.GeometricNef
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem actual_outer_betti_pullback_iso
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (e : X ≅ Y) [e.hom.IsOver (Spec (.of k))] (C : LineBundleClass Y) (i : ℕ) :
    betti k (LineBundleClass.pullback e.hom C) i = betti k C i := by
  obtain ⟨M,rfl⟩ := mk_surjective C
  rw [LineBundleClass.pullback_mk,betti_mk,betti_mk,InvertibleSheaf.pullback_obj_obj]
  exact Scheme.Hom.finrank_cohomology_pullback_of_isIso e.hom k M.obj i

theorem actual_original_disjoint_outer_signed_betti_planeDim
    {k : Type u} [Field k]
    {A B : Type u} [Fintype A] [Fintype B] {s : ℕ}
    (p : A ⊕ B → k × k) (hp : Function.Injective p) (σ : A ⊕ B ≃ Fin s) :
    let p₀ : A → k × k := fun i => p (.inl i)
    let pF : Fin s → k × k := p ∘ σ.symm
    let I := originalFiniteProjectiveCenter p₀
    let P := originalFiniteProjectiveCenter pF
    ∀ (q : B → (Spec (.of k) ⟶ I.blowup))
      (_hq : ∀ j, q j ≫ I.blowupToBase = originalPointX₀ (p (.inr j)).1 (p (.inr j)).2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p₀ i).1 (p₀ i).2).ker.comap
        I.blowupToBase).IsEffectiveCartier)
      (_hCartP : ∀ t, ((originalPointX₀ (pF t).1 (pF t).2).ker.comap
        P.blowupToBase).IsEffectiveCartier),
      let L : I.blowup.IdealSheafData := ⨅ j, (q j).ker
      let X := L.blowup
      let _ : X.Over (Spec (.of k)) := ⟨L.blowupToBase ≫ originalGlobalFirstGround p₀⟩
      ∀ (hCart₂ : ∀ j, ((q j).ker.comap L.blowupToBase).IsEffectiveCartier)
        (d : ℕ) (a : A → ℕ) (b : B → ℕ),
        betti k (originalFiniteTwoStageSignedClass p₀ q hCart₁ hCart₂ (d : ℤ)
          (fun i => (a i : ℤ)) (fun j => (b j : ℤ))) 0 =
          planeDim (fun t => Sum.elim a b (σ.symm t)) pF (d+1) := by
  classical
  intro p₀ pF I P q hq hCart₁ hCartP L X ovX hCart₂ d a b
  let π₀ := Proj.toSpecCoeff (grade k)
  let Z := P.blowup
  let _ : X.Over (Spec (.of k)) := ovX
  let _ : Z.Over (Spec (.of k)) := ⟨P.blowupToBase ≫ π₀⟩
  have hpF : Function.Injective pF := hp.comp σ.symm.injective
  obtain ⟨e,hBase,hClass⟩ :=
    actual_original_disjoint_outer_marked_signed_classes p hp σ q hq hCart₁ hCartP hCart₂
  let _ : e.hom.IsOver (Spec (.of k)) := ⟨by
    change e.hom ≫ P.blowupToBase ≫ π₀ = L.blowupToBase ≫ I.blowupToBase ≫ π₀
    rw [← Category.assoc,hBase,Category.assoc]⟩
  let mF (t : Fin s) := Sum.elim a b (σ.symm t)
  let C : LineBundleClass Z :=
    LineBundleClass.pullback P.blowupToBase (originalPlaneHyperplaneClass k)^(d : ℤ) *
      ∏ t, mk (hCartP t).toInvertibleSheaf ^ (mF t : ℤ)
  let vA (i : A) : ℤ := a i
  let vB (j : B) : ℤ := b j
  have hW (t : Fin s) : Sum.elim vA vB (σ.symm t) = (mF t : ℤ) := by
    change Sum.elim (fun i => (a i : ℤ)) (fun j => (b j : ℤ)) (σ.symm t) =
      ((Sum.elim a b (σ.symm t) : ℕ) : ℤ)
    cases σ.symm t <;> rfl
  have hC : LineBundleClass.pullback e.hom C =
      originalFiniteTwoStageSignedClass p₀ q hCart₁ hCart₂ (d : ℤ) vA vB := by
    have h := hClass (d : ℤ) vA vB
    simp only [hW] at h
    exact h
  have hCRead : betti k C 0 = planeDim mF pF (d+1) := by
    have h := actual_original_ordinary_total_transform_hZero_planeDim pF hpF hCartP d mF
    simpa only [C,inv_zpow',neg_neg] using h
  exact (congrArg (fun A : LineBundleClass X => betti k A 0) hC.symm).trans
    ((actual_outer_betti_pullback_iso e C 0).trans hCRead)

end
end BiranII.JointOrdinary
