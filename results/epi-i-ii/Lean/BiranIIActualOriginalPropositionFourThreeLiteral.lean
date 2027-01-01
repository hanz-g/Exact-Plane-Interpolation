import BiranIIActualOriginalPropositionFourThree

/-! Independent literal of original Proposition 4.3: on the same arbitrary
fixed original blowup tower, actual nonnef isotropic direction forces the
positive quadratic defect in all sufficiently large normalized degrees. -/
namespace BiranII.JointOrdinary.Literal
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open Filter Topology
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem literal_actual_original_proposition_four_three
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    (T : OriginalMarkedPlaneTower k X π n) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (H : LineBundleClass X) (E : Fin n → LineBundleClass X),
      OriginalMarkedTotalTransformRoster k T H E ∧
      ∃ (hInt : IsIntegral X) (hNoeth : IsLocallyNoetherian X)
        (hProj : X.IsProjectiveOver k)
        (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
        (hDim : topologicalKrullDim X ≤ 2),
        let _ : IsIntegral X := hInt
        let _ : IsLocallyNoetherian X := hNoeth
        let _ : X.IsProjectiveOver k := hProj
        let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
        Function.Bijective (fun z : ℤ × (Fin n → ℤ) =>
          H^z.1 * ∏ i, E i ^ (-z.2 i)) ∧
        (let D (d : ℤ) (m : Fin n → ℤ) := H^d * ∏ i, E i ^ (-m i)
          let N (w : Fin n → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
            (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
          ∀ (R : ℕ → ℝ) (d : ℕ → ℤ) (m : ℕ → Fin n → ℤ) (w : Fin n → ℝ),
            Tendsto R atTop atTop →
            Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1) →
            (∀ i, Tendsto (fun j => (m j i : ℝ)/R j) atTop (𝓝 (w i))) →
            (∑ i, w i^2) = 1 →
            (¬ ∀ η : CodimensionOnePoint X, 0 ≤
              (classIntersectionForm k hDim).baseChange ℝ (N w)
                ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
            ∃ ε : ℝ, 0 < ε ∧
              ∀ᶠ j in atTop, ε*(R j)^2 ≤ (betti k (D (d j) (m j)) 0 : ℝ) -
                max (LineBundleClass.eulerCharBelow k (D (d j) (m j)) 3 : ℝ) 0) :=
  BiranII.JointOrdinary.actual_original_proposition_four_three T

end
end BiranII.JointOrdinary.Literal
