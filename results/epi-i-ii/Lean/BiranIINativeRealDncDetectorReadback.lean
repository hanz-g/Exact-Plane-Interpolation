import BiranIINativeRealPicardCurveReadback

/-! Original II Proposition 2.1 actual geometric detector readbacks.
The strict outer and selected central inner class identities hold for
all original real weights; specialize those same identities without
choosing a new model or a new marking. The base pullback vanishes on
each inner component, and any horizontal relative ideal class
vanishes on the old and all foreign inner components. -/
namespace BiranII.NativeRealDncDetectorReadback
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u v w

private theorem real_weighted_delta_sum {X : Scheme.{u}} {κ : Type w} [Fintype κ]
    [DecidableEq κ] (H : κ → LineBundleClass X) (a : κ) :
    (∑ b, (if b = a then (1 : ℝ) else 0) ⊗ₜ[ℤ] Additive.ofMul (H b)) =
      (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (H a) := by
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left (show a = a from rfl)]
  · intro b _ hb
    rw [ite_eq_right hb,TensorProduct.zero_tmul]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

theorem actual_native_outer_horizontal_detector_zero
    {T X Z Y : Scheme.{u}} {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
    (j : T ⟶ Z) (e : T ≅ X) (fY : Z ⟶ Y) (β : X ⟶ Y)
    (V : ι → LineBundleClass Z) (Vold : ι → LineBundleClass X)
    (H : κ → LineBundleClass Z)
    (hClass : ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : κ → ℝ),
      nativeRealPicPullback j
        (nativeRealPicPullback fY D₀ +
          (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) +
          ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (V i)) =
      nativeRealPicPullback e.hom
        (nativeRealPicPullback β D₀ +
          ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (Vold i))) :
    ∀ a : κ, nativeRealPicPullback j ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (H a)) = 0 := by
  classical
  intro a
  have h := hClass 0 (fun _ => 0) (fun b => if b = a then 1 else 0)
  simpa [real_weighted_delta_sum] using h

theorem actual_native_inner_base_and_foreign_horizontal_detectors_zero
    {T X Z Y P : Scheme.{u}} {ι : Type v} [Fintype ι] {Marks : ι → Type w}
    [Fintype (Σ b, Marks b)] (i : ι) [Fintype (Marks i)]
    (j : T ⟶ Z) (e : T ≅ X) (fY : Z ⟶ Y) (β : X ⟶ P)
    (V : ι → LineBundleClass Z) (O : LineBundleClass P)
    (H : (Σ b, Marks b) → LineBundleClass Z) (Hi : Marks i → LineBundleClass X)
    (hClass : ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ b, Marks b) → ℝ),
      nativeRealPicPullback j
        (nativeRealPicPullback fY D₀ +
          (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) +
          ∑ b, nV b ⊗ₜ[ℤ] Additive.ofMul (V b)) =
      nativeRealPicPullback e.hom
        (nativeRealPicPullback β (nV i ⊗ₜ[ℤ] Additive.ofMul O) +
          ∑ a : Marks i, nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (Hi a))) :
    (∀ D₀ : NativeRealPic Y,
      nativeRealPicPullback j (nativeRealPicPullback fY D₀) = 0) ∧
    (∀ a : Σ b, Marks b, a.1 ≠ i →
      nativeRealPicPullback j ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (H a)) = 0) := by
  classical
  refine ⟨?_,?_⟩
  · intro D₀
    simpa using hClass D₀ (fun _ => 0) (fun _ => 0)
  · intro a ha
    have hOff (b : Marks i) : (⟨i,b⟩ : Σ j, Marks j) ≠ a :=
      fun h => ha (congrArg Sigma.fst h).symm
    have h := hClass 0 (fun _ => 0) (fun b => if b = a then 1 else 0)
    simpa [real_weighted_delta_sum,hOff] using h

end
end BiranII.NativeRealDncDetectorReadback
