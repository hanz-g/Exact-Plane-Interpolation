import BiranIINativeProperIntegralCurveAmpleDegree
import BiranIINativeCartierIdealCurveDegreeSupport
import BiranIINativeRealPicardCurveReadback
import BiranIISecondCenterDisjointIdealBaseChange
import TauCeti.AlgebraicGeometry.Blowup.Ample

/-! Strict-old Prop2.1 positivity on the actual ordinary generic
marked blowup. The actual base-degree detectors vanish on this
curve. The total exceptional ideal is relatively ample, so its
product of native ideal classes has positive degree after adding
a base ample pullback whose degree is zero. Some marked ideal
has positive degree, forcing the entire curve into that labelled
support; all other marked supports are disjoint and their degrees
vanish. Hence every strictly positive original exceptional
coefficient makes the actual signed class strictly positive. -/
namespace BiranII.NativeMarkedStrictOldCurvePositivity
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback BiranII.SecondCenterDisjointIdealBaseChange
open BiranII.NativeProperIntegralCurveAmpleDegree BiranII.NativeCartierIdealCurveDegreeSupport
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w
theorem actual_native_marked_strict_old_curve_positivity
    (K : Type u) [Field K] {T Y C : Scheme.{u}} [IsLocallyNoetherian T]
    [IsIntegral C] [C.Over (Spec (CommRingCat.of K))]
    [IsProper (C ↘ Spec (CommRingCat.of K))]
    [RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K))]
    (hDim : topologicalKrullDim C = 1)
    (q : T ⟶ Y) [IsAffineHom q]
    (aY : LineBundleClass Y) (hAY : aY.IsAmple)
    {ν : Type w} [Fintype ν]
    (m : ν → (Spec (CommRingCat.of K) ⟶ T))
    (hd : Pairwise fun a b => Disjoint ((m a).ker.support : Set ↥T) ((m b).ker.support : Set ↥T)) :
    let I : T.IdealSheafData := ⨅ a, (m a).ker
    let β := I.blowupToBase
    let E (a : ν) := (m a).ker.comap β
    ∀ (hCart : ∀ a, (E a).IsEffectiveCartier)
      (f : C ⟶ I.blowup) [IsClosedImmersion f],
      (∀ A : NativeRealPic Y,
        nativeRealCurveDegree K f (nativeRealPicPullback (β ≫ q) A) = 0) →
      ∀ (D₀ : NativeRealPic Y) (n : ν → ℝ), (∀ a, 0 < n a) →
        0 < nativeRealCurveDegree K f
          (nativeRealPicPullback (β ≫ q) D₀ +
            ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)) := by
  classical
  intro I β E hCart f hClosed hBase D₀ n hN
  have hIprod : I = ∏ a, (m a).ker :=
    disjoint_supported_ideal_iInf_eq_product (fun a => (m a).ker) hd
  have hProd : I.comap β = ∏ a, E a :=
    (congrArg (fun J : T.IdealSheafData => J.comap β) hIprod).trans
      (comap_prod Finset.univ (fun a => (m a).ker) β)
  let hProdCart : (∏ a, E a).IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod (fun a _ => hCart a)
  let B : LineBundleClass I.blowup := mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
  have hBProd : B = ∏ a, mk (hCart a).toInvertibleSheaf := by
    calc
      _ = mk hProdCart.toInvertibleSheaf :=
        mk_toInvertibleSheaf_congr I.isEffectiveCartier_comap_blowupToBase hProdCart hProd
      _ = ∏ a ∈ (Finset.univ : Finset ν).attach, mk (hCart (a : ν)).toInvertibleSheaf :=
        mk_toInvertibleSheaf_prod Finset.univ (fun a _ => hCart a)
      _ = _ := Finset.prod_attach Finset.univ (fun a => mk (hCart a).toInvertibleSheaf)
  have hRA : B.IsRelativelyAmple β :=
    (I.isRelativelyAmple_comap_blowupToBase_iff).mpr inferInstance
  obtain ⟨N,hAmp⟩ := (hRA.eventually_isAmple_mul_pullback_pow (hAY.pullback q)).exists
  let _ : IsClosedImmersion f := hClosed
  have hPos : 0 < intersectionNumber K f (B * LineBundleClass.pullback β (LineBundleClass.pullback q aY) ^ N) :=
    actual_native_proper_integral_curve_ample_degree_positive K hDim _ (hAmp.pullback f)
  have hBaseInt : intersectionNumber K f (LineBundleClass.pullback (β ≫ q) aY) = 0 := by
    have h := hBase ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul aY)
    have hpb : nativeRealPicPullback (β ≫ q) ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul aY) =
        (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.pullback (β ≫ q) aY) := by
      simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
        Scheme.Hom.picardPullbackLinearMap_ofMul]
    rw [hpb,actual_native_real_curve_degree_tmul,one_mul] at h
    exact_mod_cast h
  have hSum : 0 < ∑ a, intersectionNumber K f (mk (hCart a).toInvertibleSheaf) := by
    simpa only [intersectionNumber_mul_of_isIntegral,intersectionNumber_pow_of_isIntegral,
      LineBundleClass.pullback_comp,hBaseInt,mul_zero,add_zero,hBProd,
      intersectionNumber_prod_of_isIntegral] using hPos
  obtain ⟨i,hi⟩ : ∃ i : ν, 0 < intersectionNumber K f (mk (hCart i).toInvertibleSheaf) := by
    by_contra hNo
    have hAll (a : ν) : intersectionNumber K f (mk (hCart a).toInvertibleSheaf) ≤ 0 :=
      le_of_not_gt (fun ha => hNo ⟨a,ha⟩)
    exact (not_lt_of_ge (Finset.sum_nonpos fun a _ => hAll a)) hSum
  have hIn : Set.range f ⊆ ((E i).support : Set ↥I.blowup) :=
    (actual_native_cartier_ideal_curve_degree_support K f (E i) (hCart i)).1 hi
  have hDisj : Pairwise fun a b => Disjoint ((E a).support : Set ↥I.blowup)
      ((E b).support : Set ↥I.blowup) := by
    intro a b hab
    change Disjoint (((m a).ker.comap β).support : Set ↥I.blowup)
      (((m b).ker.comap β).support : Set ↥I.blowup)
    rw [support_comap,support_comap]
    exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (hd hab) hx hy)
  have hOther (a : ν) (ha : a ≠ i) : intersectionNumber K f (mk (hCart a).toInvertibleSheaf) = 0 :=
    (actual_native_cartier_ideal_curve_degree_support K f (E a) (hCart a)).2
      (Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (hDisj ha.symm) (hIn hx) hy))
  rw [map_add,hBase D₀,map_sum,zero_add]
  have hWeighted : (∑ a, nativeRealCurveDegree K f
      (n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf))) =
      n i * (intersectionNumber K f (mk (hCart i).toInvertibleSheaf) : ℝ) := by
    calc
      _ = ∑ a, n a * (intersectionNumber K f (mk (hCart a).toInvertibleSheaf) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        exact actual_native_real_curve_degree_tmul K f (n a) (mk (hCart a).toInvertibleSheaf)
      _ = n i * (intersectionNumber K f (mk (hCart i).toInvertibleSheaf) : ℝ) := by
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        intro a _ ha
        rw [hOther a ha,Int.cast_zero,mul_zero]
  rw [hWeighted]
  exact mul_pos (hN i) (by exact_mod_cast hi)

end
end BiranII.NativeMarkedStrictOldCurvePositivity
