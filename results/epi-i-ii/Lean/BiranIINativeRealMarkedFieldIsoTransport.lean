import BiranIINativeRealCurveDegreeFieldIso

/-! Real divisor-class and integral proper curve detector transport
on an actual field-isomorphic marked model. The base real class is
pulled from the actual common X and the separately labelled line
classes match under the actual isomorphism. This is not arbitrary
line-bundle descent or a new proof of the general field degree
comparison. All real coefficients are allowed. -/
namespace BiranII.NativeRealMarkedFieldIsoTransport
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_real_marked_field_iso_transport
    (k K : Type u) [Field k] [Field K] (e : k ≃+* K)
    {X Z Z' : Scheme.{u}} (B : Z' ≅ Z)
    (s : Z ⟶ Spec (.of k)) (s' : Z' ⟶ Spec (.of K))
    (q : Z ⟶ X) (q' : Z' ⟶ X)
    (hGround : B.hom ≫ s = s' ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
    (hBase : B.hom ≫ q = q')
    {ι : Type v} [Fintype ι]
    (E : ι → LineBundleClass Z) (E' : ι → LineBundleClass Z')
    (hE : ∀ i, LineBundleClass.pullback B.hom (E i) = E' i)
    (D₀ : NativeRealPic X) (n : ι → ℝ) :
    let D : NativeRealPic Z := nativeRealPicPullback q D₀ +
      ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (E i)
    let D' : NativeRealPic Z' := nativeRealPicPullback q' D₀ +
      ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (E' i)
    nativeRealPicPullback B.hom D = D' ∧
    ∀ {C : Scheme.{u}} (p : C ⟶ Spec (.of K))
      [IsProper p] [IsIntegral C] [RelativeDimensionLE 1 p] (f : C ⟶ Z')
      (_hF : f ≫ s' = p),
      let p₀ := p ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
      ∃ (hP₀ : IsProper p₀) (hD₀ : RelativeDimensionLE 1 p₀),
        letI : C.Over (Spec (.of K)) := ⟨p⟩
        letI : C.Over (Spec (.of k)) := ⟨p₀⟩
        letI : IsProper (C ↘ Spec (.of K)) := inferInstanceAs (IsProper p)
        letI : RelativeDimensionLE 1 (C ↘ Spec (.of K)) :=
          inferInstanceAs (RelativeDimensionLE 1 p)
        letI : IsProper (C ↘ Spec (.of k)) := hP₀
        letI : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := hD₀
        (f ≫ B.hom) ≫ s = p₀ ∧
        (IsClosedImmersion f → IsClosedImmersion (f ≫ B.hom)) ∧
        nativeRealCurveDegree K f D' = nativeRealCurveDegree k (f ≫ B.hom) D := by
  classical
  intro D D'
  have hB : nativeRealPicPullback B.hom (nativeRealPicPullback q D₀) =
      nativeRealPicPullback q' D₀ := by
    calc
      _ = nativeRealPicPullback (B.hom ≫ q) D₀ :=
        (congrArg (fun L : NativeRealPic X →ₗ[ℝ] NativeRealPic Z' => L D₀)
          (actual_native_real_pic_pullback_comp B.hom q)).symm
      _ = _ := congrArg (fun a : Z' ⟶ X => nativeRealPicPullback a D₀) hBase
  have hSum : nativeRealPicPullback B.hom
      (∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (E i)) =
      ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (E' i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
      Scheme.Hom.picardPullbackLinearMap_ofMul,hE]
  have hClass : nativeRealPicPullback B.hom D = D' := by
    change nativeRealPicPullback B.hom
      (nativeRealPicPullback q D₀ + ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (E i)) =
      nativeRealPicPullback q' D₀ + ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (E' i)
    rw [map_add,hB,hSum]
  refine ⟨hClass,?_⟩
  intro C p _ _ _ f hF p₀
  obtain ⟨hP₀,hD₀,hDeg⟩ :=
    BiranII.NativeRealCurveDegreeFieldIso.actual_native_real_curve_degree_field_iso
      k K e p (f ≫ B.hom)
  refine ⟨hP₀,hD₀,?_,?_,?_⟩
  · calc
      _ = f ≫ (B.hom ≫ s) := Category.assoc _ _ _
      _ = f ≫ (s' ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) :=
        congrArg (fun a : Z' ⟶ Spec (.of k) => f ≫ a) hGround
      _ = (f ≫ s') ≫ Spec.map (CommRingCat.ofHom e.toRingHom) :=
        (Category.assoc _ _ _).symm
      _ = p₀ := congrArg (fun a : C ⟶ Spec (.of K) =>
        a ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) hF
  · intro hf
    let _ : IsClosedImmersion f := hf
    infer_instance
  · let _ : C.Over (Spec (.of K)) := ⟨p⟩
    let _ : C.Over (Spec (.of k)) := ⟨p₀⟩
    let _ : IsProper (C ↘ Spec (.of K)) := inferInstanceAs (IsProper p)
    let _ : RelativeDimensionLE 1 (C ↘ Spec (.of K)) := inferInstanceAs (RelativeDimensionLE 1 p)
    let _ : IsProper (C ↘ Spec (.of k)) := hP₀
    let _ : RelativeDimensionLE 1 (C ↘ Spec (.of k)) := hD₀
    calc
      _ = nativeRealCurveDegree K f (nativeRealPicPullback B.hom D) :=
        congrArg (fun x : NativeRealPic Z' => nativeRealCurveDegree K f x) hClass.symm
      _ = nativeRealCurveDegree K (f ≫ B.hom) D :=
        actual_native_real_curve_degree_pullback K f B.hom D
      _ = _ := hDeg.2 D

end
end BiranII.NativeRealMarkedFieldIsoTransport
