import BiranIINativeRuledPrimitiveGram
import BiranIINativeRealLineSectionIntersection

/-! The original real ruling coordinates are real scalar extension
of the actual native Chow surface pairing. No test on a numerical
proxy is substituted for a genuine nef condition. -/
namespace BiranII.NativeRuledRealIntersection
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledTotalIntersection
open BiranII.NativeRuledPrimitiveGram
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

def nativeRuledRealClass {X : Scheme.{u}} {r : ℕ}
    (S F : LineBundleClass X) (E : Fin r → LineBundleClass X)
    (a b : ℝ) (v : Fin r → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
  (a ⊗ₜ[ℤ] Additive.ofMul S) + (b ⊗ₜ[ℤ] Additive.ofMul F) +
    ∑ i, (-v i) ⊗ₜ[ℤ] Additive.ofMul (E i)

theorem actual_native_ruled_total_real_intersection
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
      ∀ (a b : ℝ) (v : Fin r → ℝ) (x y : ℤ) (w : Fin r → ℕ),
        (classIntersectionForm k hdim).baseChange ℝ (nativeRuledRealClass S F E a b v)
          ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (nativeRuledTotalMarkedClass S F E x y w)) =
        -(h:ℝ)*a*(x:ℝ) + a*(y:ℝ) + b*(x:ℝ) - ∑ i,v i*(w i:ℝ) := by
  classical
  intro ov
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hFact,hDim⟩ := actual_native_ruled_total_factorial_dimension π S F E hPrior
  have hGeom := hPrior
  unfold NativeRuledTotalEulerInput at hGeom
  obtain ⟨hInt,hProper,hSmooth,hProj,_hEuler⟩ := hGeom
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : X.IsProjectiveOver k := hProj
  have hNoeth : AlgebraicGeometry.IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
  let hd : topologicalKrullDim X ≤ 2 := hDim.le
  refine ⟨hInt,hNoeth,hProj,hFact,hd,?_⟩
  intro intX noethX projX factX a b v x y w
  let _ : IsIntegral X := intX
  let _ : AlgebraicGeometry.IsNoetherian X := noethX
  let _ : X.IsProjectiveOver k := projX
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := factX
  let D := nativeRuledTotalMarkedClass S F E x y w
  let B := (classIntersectionForm k hd).baseChange ℝ
  let W : ℝ ⊗[ℤ] Additive (LineBundleClass X) := (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul D
  let g := B.flip W
  have hEval (c : ℝ) (L : LineBundleClass X) :
      g (c ⊗ₜ[ℤ] Additive.ofMul L) = c*(classIntersectionNumber k X L D:ℝ) := by
    change (classIntersectionForm k hd).baseChange ℝ
      (c ⊗ₜ[ℤ] Additive.ofMul L) ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul D) = _
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp only [mul_one,zsmul_eq_mul]
    exact mul_comm _ _
  have hPairs := actual_native_ruled_basis_pairing π S F E hPrior x y w
  have hS : classIntersectionNumber k X S D = -(h:ℤ)*x+y := hPairs.1
  have hF : classIntersectionNumber k X F D = x := hPairs.2.1
  have hE (i : Fin r) : classIntersectionNumber k X (E i) D = (w i:ℤ) := by
    have hi : classIntersectionNumber k X (E i)⁻¹ D = -(w i:ℤ) := hPairs.2.2 i
    rw [classIntersectionNumber_inv_left k hd] at hi
    omega
  change g ((a ⊗ₜ[ℤ] Additive.ofMul S) + (b ⊗ₜ[ℤ] Additive.ofMul F) +
    ∑ i, (-v i) ⊗ₜ[ℤ] Additive.ofMul (E i)) = _
  simp only [map_add,map_sum,hEval,hS,hF,hE,Int.cast_add,Int.cast_neg,
    Int.cast_mul,Int.cast_natCast,neg_mul,Finset.sum_neg_distrib]
  ring

end
end BiranII.NativeRuledRealIntersection
