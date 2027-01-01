import BiranIINativeRealInnerVerticalClass

/-! Original II Proposition 2.1 native real class on the selected
inner component. Use the actual integral primitive class identities
and the exact own labels of the Sigma roster, not a numerical model.
The original real base vanishes, only the own vertical coefficient
survives, and precisely the own marked horizontal coefficients occur
on the same official blowup. -/
namespace BiranII.NativeRealInnerClassReadback
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback BiranII.NativeRealInnerVerticalClass
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u v w

theorem actual_native_real_inner_horizontal_class
    {T X Z : Scheme.{u}} {ι : Type v} {Marks : ι → Type w}
    [Fintype (Σ b, Marks b)] (i : ι) [Fintype (Marks i)]
    (j : T ⟶ Z) (e : T ≅ X)
    (H : (Σ b, Marks b) → LineBundleClass Z)
    (Hi : Marks i → LineBundleClass X)
    (hOwn : ∀ a : Marks i, LineBundleClass.pullback j (H ⟨i,a⟩) =
      LineBundleClass.pullback e.hom (Hi a))
    (hForeign : ∀ a : Σ b, Marks b, a.1 ≠ i → LineBundleClass.pullback j (H a) = 1)
    (nH : (Σ b, Marks b) → ℝ) :
    nativeRealPicPullback j (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) =
      nativeRealPicPullback e.hom (∑ a : Marks i, nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (Hi a)) := by
  classical
  let emb : Marks i ↪ Σ b, Marks b :=
    ⟨fun a => ⟨i,a⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  let h (a : Σ b, Marks b) : NativeRealPic T :=
    nativeRealPicPullback j (nH a ⊗ₜ[ℤ] Additive.ofMul (H a))
  let g (a : Marks i) : NativeRealPic T :=
    nativeRealPicPullback e.hom (nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (Hi a))
  have hZero (a : Σ b, Marks b) (ha : a ∉ (Finset.univ : Finset (Marks i)).map emb) :
      h a = 0 := by
    have hne : a.1 ≠ i := by
      intro he
      rcases a with ⟨b,mark⟩
      change b = i at he
      subst b
      exact ha (Finset.mem_map.mpr ⟨mark,Finset.mem_univ _,rfl⟩)
    change nativeRealPicPullback j (nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) = 0
    simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
      Scheme.Hom.picardPullbackLinearMap_ofMul,hForeign a hne]
    change nH a ⊗ₜ[ℤ] (0 : Additive (LineBundleClass T)) = 0
    simp only [TensorProduct.tmul_zero]
  have hRead (a : Marks i) : h (emb a) = g a := by
    change nativeRealPicPullback j (nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (H ⟨i,a⟩)) =
      nativeRealPicPullback e.hom (nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (Hi a))
    simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
      Scheme.Hom.picardPullbackLinearMap_ofMul,hOwn]
  rw [map_sum,map_sum]
  change (∑ a, h a) = ∑ a, g a
  calc
    _ = ∑ a ∈ (Finset.univ : Finset (Marks i)).map emb, h a :=
      (Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hZero a ha)).symm
    _ = ∑ a, h (emb a) := by rw [Finset.sum_map]
    _ = _ := Finset.sum_congr rfl (fun a _ => hRead a)

theorem actual_native_real_inner_class_restriction
    {T X Z Y Vbase P : Scheme.{u}} {ι : Type v} [Fintype ι] {Marks : ι → Type w}
    [Fintype (Σ b, Marks b)] (i : ι) [Fintype (Marks i)]
    (j : T ⟶ Z) (e : T ≅ X) (fY : Z ⟶ Y) (qV : Z ⟶ Vbase) (β : X ⟶ P)
    (V : ι → LineBundleClass Vbase) (O : ℤ → LineBundleClass P)
    (H : (Σ b, Marks b) → LineBundleClass Z) (Hi : Marks i → LineBundleClass X)
    (hBase : ∀ C : LineBundleClass Y,
      LineBundleClass.pullback j (LineBundleClass.pullback fY C) = 1)
    (hO : O 0 = 1)
    (hNat : ∀ nV : ι → ℕ, LineBundleClass.pullback j
      (LineBundleClass.pullback qV (∏ b, V b ^ (nV b : ℤ))) =
        LineBundleClass.pullback e.hom (LineBundleClass.pullback β (O (nV i : ℤ))))
    (hOwn : ∀ a : Marks i, LineBundleClass.pullback j (H ⟨i,a⟩) =
      LineBundleClass.pullback e.hom (Hi a))
    (hForeign : ∀ a : Σ b, Marks b, a.1 ≠ i → LineBundleClass.pullback j (H a) = 1)
    (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ b, Marks b) → ℝ) :
    let Drel : NativeRealPic Z := nativeRealPicPullback fY D₀ +
      (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) +
      ∑ b, nV b ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.pullback qV (V b))
    let Dinner : NativeRealPic X := nativeRealPicPullback β (nV i ⊗ₜ[ℤ] Additive.ofMul (O 1)) +
      ∑ a : Marks i, nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (Hi a)
    nativeRealPicPullback j Drel = nativeRealPicPullback e.hom Dinner ∧
    ∀ (k : Type u) [Field k] {C : Scheme.{u}}
      [C.Over (Spec (.of k))] [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
      [RelativeDimensionLE 1 (C ↘ Spec (.of k))] (f : C ⟶ T),
      nativeRealCurveDegree k f (nativeRealPicPullback j Drel) =
        nativeRealCurveDegree k (f ≫ e.hom) Dinner := by
  classical
  intro Drel Dinner
  let B : NativeRealPic Z := nativeRealPicPullback fY D₀
  let A : NativeRealPic Z := ∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)
  let W : NativeRealPic Z := ∑ b, nV b ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.pullback qV (V b))
  let L : NativeRealPic P := nV i ⊗ₜ[ℤ] Additive.ofMul (O 1)
  let E : NativeRealPic X := ∑ a : Marks i, nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (Hi a)
  have hNat' (nV : ι → ℕ) :
      LineBundleClass.pullback j (LineBundleClass.pullback qV (∏ b, V b ^ (nV b : ℤ))) =
        LineBundleClass.pullback (e.hom ≫ β) (O (nV i : ℤ)) :=
    (hNat nV).trans (LineBundleClass.pullback_comp e.hom β _)
  have hW : nativeRealPicPullback j (B + W) =
      nativeRealPicPullback (e.hom ≫ β) L :=
    actual_native_real_inner_vertical_class j fY qV (e.hom ≫ β) i V O hBase hO hNat' D₀ nV
  have hA : nativeRealPicPullback j A = nativeRealPicPullback e.hom E :=
    actual_native_real_inner_horizontal_class i j e H Hi hOwn hForeign nH
  have hBeta : nativeRealPicPullback (e.hom ≫ β) L =
      nativeRealPicPullback e.hom (nativeRealPicPullback β L) :=
    congrArg (fun f : NativeRealPic P →ₗ[ℝ] NativeRealPic T => f L)
      (actual_native_real_pic_pullback_comp e.hom β)
  have hClass : nativeRealPicPullback j Drel = nativeRealPicPullback e.hom Dinner := by
    change nativeRealPicPullback j (B + A + W) =
      nativeRealPicPullback e.hom (nativeRealPicPullback β L + E)
    calc
      _ = nativeRealPicPullback j (B + W + A) :=
        congrArg (nativeRealPicPullback j) (add_right_comm B A W)
      _ = nativeRealPicPullback j (B + W) + nativeRealPicPullback j A :=
        map_add _ _ _
      _ = nativeRealPicPullback e.hom (nativeRealPicPullback β L) +
          nativeRealPicPullback e.hom E := by rw [hW,hBeta,hA]
      _ = _ := (map_add _ _ _).symm
  refine ⟨hClass,?_⟩
  intro k _ C _ _ _ _ f
  rw [hClass]
  exact actual_native_real_curve_degree_pullback k f e.hom Dinner

end
end BiranII.NativeRealInnerClassReadback
