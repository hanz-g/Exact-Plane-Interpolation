import BiranIIActualOriginalLemmaFourFour

/-! Paper II, Lemma 4.4 on any literal same actual marked plane blowup tower, including
infinitely near centers. Actual total-transform classes, native Chow real nefness, exact signed
RR and actual H² vanishing imply rationality; the relative-open statement follows from the
genuine two-coordinate unit-sphere path. The canonical numerical line class is the literal
marked class D(-3;-1,...,-1). -/
namespace BiranII.JointOrdinary.Literal
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem literal_actual_original_lemma_four_four
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hDim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let D (d : ℤ) (m : Fin n → ℤ) : LineBundleClass X := H^d * ∏ i, E i ^ (-m i)
      let N (w : Fin n → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
        (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
      let nef (w : Fin n → ℝ) : Prop :=
        ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ (N w)
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
      (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → (∑ i,(w i)^2) = 1 →
        nef w → (∑ i,w i) < 3 → ∀ i, ∃ q : ℚ, w i = (q : ℝ)) ∧
      (2 ≤ n → ∀ U : Set (Fin n → ℝ), IsOpen U →
        (∀ w ∈ U, (∀ i, 0 ≤ w i) → (∑ i,(w i)^2) = 1 → nef w) →
        ∀ w ∈ U, (∀ i, 0 ≤ w i) → (∑ i,(w i)^2) = 1 →
        3 < (∑ i,w i) ∧
          0 < (classIntersectionForm k hDim).baseChange ℝ (N w)
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (D (-3) (fun _ => -1)))) :=
  actual_original_lemma_four_four hRoster

end
end BiranII.JointOrdinary.Literal
