import BiranIIActualOriginalDisjointOuterSignedBettiPlaneDim
import BiranIIActualOriginalOuterHZeroSignedBetti

/-! Compose the two actual native zeroth-Betti readbacks on the
same original outer marked model. This is the exact original
outerOnY value used by Corollary 4.7, not a rank assumption. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.GeometricNef
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.JointGluing
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalLabelledPointDisjointness
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageWeightedSignedClass
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_disjoint_outer_hZero_planeDim
    {k : Type u} [Field k] [CharZero k]
    {A B : Type u} [Fintype A] [Fintype B] [DecidableEq B] {s : ℕ}
    (p : A ⊕ B → k × k) (hp : Function.Injective p) (σ : A ⊕ B ≃ Fin s) :
    let p₀ : A → k × k := fun i => p (.inl i)
    let pF : Fin s → k × k := p ∘ σ.symm
    let I := originalFiniteProjectiveCenter p₀
    let P := originalFiniteProjectiveCenter pF
    ∀ (q : B → (Spec (.of k) ⟶ I.blowup))
      (_hq : ∀ j, q j ≫ I.blowupToBase = originalPointX₀ (p (.inr j)).1 (p (.inr j)).2)
      (_hCart₁ : ∀ i, ((originalPointX₀ (p₀ i).1 (p₀ i).2).ker.comap
        I.blowupToBase).IsEffectiveCartier)
      (_hCartP : ∀ t, ((originalPointX₀ (pF t).1 (pF t).2).ker.comap
        P.blowupToBase).IsEffectiveCartier),
      let L : I.blowup.IdealSheafData := ⨅ j, (q j).ker
      ∀ (_hCart₂ : ∀ j, ((q j).ker.comap L.blowupToBase).IsEffectiveCartier)
        (d : ℕ) (a : A → ℕ) (b : B → ℕ),
        outerOnY (originalGlobalFirstGround p₀) q
          (originalFiniteProjectiveWeightedLine p₀ a (d : ℤ)) b ∅ =
          (planeDim (fun t => Sum.elim a b (σ.symm t)) pF (d+1) : ℤ) := by
  classical
  intro p₀ pF I P q hq hCart₁ hCartP L hCart₂ d a b
  let π₀ := Proj.toSpecCoeff (grade k)
  let π := originalGlobalFirstGround p₀
  let Y := I.blowup
  have hp₀ : Function.Injective p₀ := fun _ _ h => Sum.inl.inj (hp h)
  have hqGround (j : B) : q j ≫ π = 𝟙 (Spec (.of k)) := by
    change q j ≫ I.blowupToBase ≫ π₀ = _
    rw [← Category.assoc,hq]
    exact originalPointX₀_over_coefficients (p (.inr j)).1 (p (.inr j)).2
  have hqInj : Function.Injective (fun i => q i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    let z : ↥(Spec (.of k)) := (⊥ : PrimeSpectrum k)
    have hi : I.blowupToBase (q i z) = originalPointX₀ (p (.inr i)).1 (p (.inr i)).2 z :=
      (Scheme.Hom.comp_apply (q i) I.blowupToBase z).symm.trans
        (congrArg (fun f : Spec (.of k) ⟶ originalPlane k => f z) (hq i))
    have hj : I.blowupToBase (q j z) = originalPointX₀ (p (.inr j)).1 (p (.inr j)).2 z :=
      (Scheme.Hom.comp_apply (q j) I.blowupToBase z).symm.trans
        (congrArg (fun f : Spec (.of k) ⟶ originalPlane k => f z) (hq j))
    have he := hi.symm.trans ((congrArg (fun x : Y => I.blowupToBase x) h).trans hj)
    exact Sum.inr.inj (hp (original_point_eq_forces_coordinates
      (p (.inr i)).1 (p (.inr i)).2 (p (.inr j)).1 (p (.inr j)).2 z z he))
  have h₁ := actual_original_outer_hZero_signed_betti
    p₀ hp₀ q hqGround hqInj hCart₁ hCart₂ d a b
  have h₂ := actual_original_disjoint_outer_signed_betti_planeDim
    p hp σ q hq hCart₁ hCartP hCart₂ d a b
  exact h₁.trans (congrArg (fun z : ℕ => (z : ℤ)) h₂)

end
end BiranII.JointOrdinary
