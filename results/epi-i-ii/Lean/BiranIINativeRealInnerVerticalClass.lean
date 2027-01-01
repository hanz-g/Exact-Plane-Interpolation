import BiranIINativeRealPicardCurveReadback

/-! Original II Proposition 2.1 inner vertical class readback.
The original preselected component has a fixed canonical plane
and all nonnegative vertical class identities. Restrict arbitrary
real Picard classes from the original surface and arbitrary real
vertical labelled coefficients, using singleton nonnegative weights;
the only surviving coefficient is the actual own label i. -/
namespace BiranII.NativeRealInnerVerticalClass
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_real_pic_pullback_zero_of_integral
    {T Z Y : Scheme.{u}} (j : T ⟶ Z) (fY : Z ⟶ Y)
    (hBase : ∀ C : LineBundleClass Y,
      LineBundleClass.pullback j (LineBundleClass.pullback fY C) = 1)
    (D₀ : NativeRealPic Y) :
    nativeRealPicPullback j (nativeRealPicPullback fY D₀) = 0 := by
  have hZero : (nativeRealPicPullback j).comp (nativeRealPicPullback fY) = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r a
    change nativeRealPicPullback j (nativeRealPicPullback fY (r ⊗ₜ[ℤ] Additive.ofMul a.toMul)) = 0
    simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
      Scheme.Hom.picardPullbackLinearMap_ofMul,hBase]
    change r ⊗ₜ[ℤ] (0 : Additive (LineBundleClass T)) = 0
    simp only [TensorProduct.tmul_zero]
  exact congrArg (fun L : NativeRealPic Y →ₗ[ℝ] NativeRealPic T => L D₀) hZero

theorem actual_native_real_inner_vertical_class
    {T Z X Y P : Scheme.{u}} {ι : Type w} [Fintype ι]
    (j : T ⟶ Z) (fY : Z ⟶ Y) (qV : Z ⟶ X) (w : T ⟶ P)
    (i : ι) (V : ι → LineBundleClass X) (O : ℤ → LineBundleClass P)
    (hBase : ∀ C : LineBundleClass Y,
      LineBundleClass.pullback j (LineBundleClass.pullback fY C) = 1)
    (hO : O 0 = 1)
    (hNat : ∀ nV : ι → ℕ, LineBundleClass.pullback j
      (LineBundleClass.pullback qV (∏ b, V b ^ (nV b : ℤ))) =
        LineBundleClass.pullback w (O (nV i : ℤ)))
    (D₀ : NativeRealPic Y) (nV : ι → ℝ) :
    nativeRealPicPullback j
      (nativeRealPicPullback fY D₀ +
        ∑ b, nV b ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.pullback qV (V b))) =
      nativeRealPicPullback w (nV i ⊗ₜ[ℤ] Additive.ofMul (O 1)) := by
  classical
  have hAtom (b : ι) :
      LineBundleClass.pullback j (LineBundleClass.pullback qV (V b)) =
        if b = i then LineBundleClass.pullback w (O 1) else 1 := by
    let d : ι → ℕ := fun a => if a = b then 1 else 0
    have hProd : (∏ a, V a ^ (d a : ℤ)) = V b := by
      rw [Finset.prod_eq_single b]
      · simp [d]
      · intro a _ hab
        simp [d,hab]
      · intro hb
        exact (hb (Finset.mem_univ b)).elim
    have h := hNat d
    rw [hProd] at h
    by_cases hb : b = i
    · subst b
      simpa [d] using h
    · have hb' : i ≠ b := Ne.symm hb
      simpa [d,hb,hb',hO,LineBundleClass.pullback_one] using h
  rw [map_add,actual_native_real_pic_pullback_zero_of_integral j fY hBase D₀,zero_add,map_sum]
  have hTerm (b : ι) :
      nativeRealPicPullback j
        (nV b ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.pullback qV (V b))) =
        if b = i then nativeRealPicPullback w
          (nV b ⊗ₜ[ℤ] Additive.ofMul (O 1)) else 0 := by
    by_cases hb : b = i
    · rw [ite_eq_left hb]
      have hh := hAtom b
      rw [ite_eq_left hb] at hh
      simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
        Scheme.Hom.picardPullbackLinearMap_ofMul,hh]
    · rw [ite_eq_right hb]
      have hh := hAtom b
      rw [ite_eq_right hb] at hh
      simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
        Scheme.Hom.picardPullbackLinearMap_ofMul,hh]
      change nV b ⊗ₜ[ℤ] (0 : Additive (LineBundleClass T)) = 0
      simp only [TensorProduct.tmul_zero]
  rw [Finset.sum_eq_single i]
  · have hi := hTerm i
    rw [ite_eq_left (show i = i from rfl)] at hi
    exact hi
  · intro b _ hb
    have hh := hTerm b
    rw [ite_eq_right hb] at hh
    exact hh
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end
end BiranII.NativeRealInnerVerticalClass
