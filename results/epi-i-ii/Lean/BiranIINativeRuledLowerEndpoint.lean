import BiranIINativeRuledRealIntersection

/-! Original Lemma 10.4 lower endpoint, on the actual marked ruled
surface and with the original real nef hypothesis on its Chow form.
A hypothetical actual nonzero section gives an effective divisor
with negative pairing, a contradiction. No vanishing axiom. -/
namespace BiranII.NativeRuledLowerEndpoint
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledRealIntersection
open BiranII.NativeRealLineSectionIntersection
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ruled_lower_endpoint
    {k : Type u} [Field k] {h : ℕ} {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) {r : ℕ} (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) (hPrior : NativeRuledTotalEulerInput k h π S F E) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z))
      (hdim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
      ∀ (x : ℕ) (_hx : 0<x) (w : Fin r → ℕ) (y : ℤ),
        let Yminus : ℝ := (h:ℝ)*(x:ℝ)/2 + (∑ i,(w i:ℝ)^2)/(2*(x:ℝ))
        let N := nativeRuledRealClass S F E (x:ℝ) Yminus (fun i => (w i:ℝ))
        (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ N
          ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
        y ≤ ⌈Yminus⌉ - 1 →
        ∀ M : InvertibleSheaf X, mk M = nativeRuledTotalMarkedClass S F E (x:ℤ) y w →
          Subsingleton Γ(M.obj,⊤) := by
  classical
  intro ov
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hPair⟩ :=
    actual_native_ruled_total_real_intersection π S F E hPrior
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,?_⟩
  intro intX noethX projX factX x hx w y Yminus N hnef hy M hM
  let _ : IsIntegral X := intX
  let _ : AlgebraicGeometry.IsNoetherian X := noethX
  let _ : X.IsProjectiveOver k := projX
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := factX
  let B := (classIntersectionForm k hdim).baseChange ℝ
  have hxR : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
  have hx0 : (x:ℝ) ≠ 0 := ne_of_gt hxR
  have hRaw : B N ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk M)) =
      -(h:ℝ)*(x:ℝ)*(x:ℝ) + (x:ℝ)*(y:ℝ) + Yminus*(x:ℝ) -
        ∑ i,(w i:ℝ)*(w i:ℝ) := by
    rw [hM]
    simpa only [Int.cast_natCast] using hPair (x:ℝ) Yminus (fun i => (w i:ℝ)) (x:ℤ) y w
  have hY : 2*(x:ℝ)*Yminus = (h:ℝ)*(x:ℝ)^2 + ∑ i,(w i:ℝ)^2 := by
    dsimp only [Yminus]
    field_simp [hx0]
  have hVal : B N ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk M)) =
      (x:ℝ)*((y:ℝ)-Yminus) := by
    rw [hRaw]
    simp only [pow_two] at hY
    nlinarith only [hY]
  have hLt : (y:ℝ) < Yminus := Int.lt_ceil.mp (by omega)
  have hNeg : B N ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk M)) < 0 := by
    rw [hVal]
    exact mul_neg_of_pos_of_neg hxR (sub_neg.mpr hLt)
  exact actual_native_real_negative_line_intersection_no_sections k hdim N M hnef hNeg

end
end BiranII.NativeRuledLowerEndpoint
