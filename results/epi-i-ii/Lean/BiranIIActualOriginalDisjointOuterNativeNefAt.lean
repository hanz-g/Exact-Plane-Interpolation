import BiranIIActualOriginalDisjointOuterRealNefIff
import BiranIIActualOriginalOrdinaryNativeNefAt

/-! The literal native real nef condition on the actual original
two-stage outer model, with all geometric witnesses proof-only and
the fixed supplied attaching points unchanged. Package the already
strict all-prime comparison with the same ordinary marked plane. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageRealIntersection
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra

def originalTwoStageNativeNefAt {k : Type u} [Field k]
    {A B : Type u} [Fintype A] [Fintype B]
    (p : A → k × k)
    (q : B → (Spec (.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (a : A → ℝ) (b : B → ℝ) : Prop :=
    let I := originalFiniteProjectiveCenter p
    let L : I.blowup.IdealSheafData := ⨅ j, (q j).ker
    let X := L.blowup
    let _ : X.Over (Spec (.of k)) := ⟨L.blowupToBase ≫ originalGlobalFirstGround p⟩
    ∃ (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap I.blowupToBase).IsEffectiveCartier)
      (hCart₂ : ∀ j, ((q j).ker.comap L.blowupToBase).IsEffectiveCartier)
      (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hDim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ
        (originalFiniteTwoStageRealClass p q hCart₁ hCart₂ 1 a b)
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))

theorem actual_original_disjoint_outer_nativeNefAt_iff
    {k : Type u} [Field k] [CharZero k]
    {A B : Type u} [Fintype A] [Fintype B] {s : ℕ}
    (p : A ⊕ B → k × k) (hp : Function.Injective p) (σ : A ⊕ B ≃ Fin s) :
    let p₀ : A → k × k := fun i => p (.inl i)
    let pF : Fin s → k × k := p ∘ σ.symm
    let I := originalFiniteProjectiveCenter p₀
    ∀ (q : B → (Spec (.of k) ⟶ I.blowup))
      (_hq : ∀ j, q j ≫ I.blowupToBase = originalPointX₀ (p (.inr j)).1 (p (.inr j)).2)
      (_hqGround : ∀ j, q j ≫ originalGlobalFirstGround p₀ = 𝟙 (Spec (.of k)))
      (_hqInj : Function.Injective (fun j => q j (⊥ : PrimeSpectrum k)))
      (a : A → ℝ) (b : B → ℝ),
      originalTwoStageNativeNefAt p₀ q a b ↔
        originalOrdinaryNativeNefAt pF (fun t => Sum.elim a b (σ.symm t)) := by
  intro p₀ pF I q hq hqGround hqInj a b
  obtain ⟨hCart₁,hCart₂,hCartP,hIntX,hNoethX,hProjX,hFactX,hDimX,
    hIntZ,hNoethZ,hProjZ,hFactZ,hDimZ,hIff⟩ :=
      actual_original_disjoint_outer_real_nef_iff p hp σ q hq hqGround hqInj
  have h := hIff a b
  unfold originalTwoStageNativeNefAt originalOrdinaryNativeNefAt
  constructor
  · rintro ⟨_hCart₁,_hCart₂,_hInt,_hNoeth,_hProj,_hFact,_hDim,hNef⟩
    exact ⟨hCartP,hIntZ,hNoethZ,hProjZ,hFactZ,hDimZ,h.mp hNef⟩
  · rintro ⟨_hCartP,_hInt,_hNoeth,_hProj,_hFact,_hDim,hNef⟩
    exact ⟨hCart₁,hCart₂,hIntX,hNoethX,hProjX,hFactX,hDimX,h.mpr hNef⟩

end
end BiranII.JointOrdinary
