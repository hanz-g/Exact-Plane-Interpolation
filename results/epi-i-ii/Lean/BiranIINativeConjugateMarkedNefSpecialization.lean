import BiranIINativeRealMarkedFieldIsoTransport
import BiranIINativeRealCurveDegreeFieldIso

/-! Transport the actual original all-curve nef/strict detector to the
same labelled conjugate native marked model. The original base class
need not descend to the countable model: its degree is invariant under
the actual conjugate base map on every actual closed integral test
curve. This consumes that invariance without re-proving it. The
horizontal primitive exceptional degrees are transported individually
under the same fixed field isomorphism and marked model isomorphism. -/
namespace BiranII.NativeConjugateMarkedNefSpecialization
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open BiranII.NativeRealMarkedFieldIsoTransport BiranII.NativeRealCurveDegreeFieldIso
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

theorem actual_native_conjugate_marked_nef_specialization
    (K L : Type u) [Field K] [Field L] (e : K ≃+* L)
    {Z Z' Y : Scheme.{u}} (B : Z' ≅ Z)
    (s : Z ⟶ Spec (CommRingCat.of K)) (s' : Z' ⟶ Spec (CommRingCat.of L))
    (q : Z ⟶ Y) (q' : Z' ⟶ Y) (g : Y ⟶ Y) (πY : Y ⟶ Spec (CommRingCat.of L))
    (hGround : B.hom ≫ s = s' ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
    (hBase : B.hom ≫ q = q' ≫ g) (hq' : q' ≫ πY = s')
    {ι : Type w} {Marks : ι → Type w'} [Fintype (Σ i, Marks i)]
    (E : (Σ i, Marks i) → LineBundleClass Z) (E' : (Σ i, Marks i) → LineBundleClass Z')
    (hE : ∀ a, LineBundleClass.pullback B.hom (E a) = E' a)
    (hInv : ∀ {C : Scheme.{u}} [C.Over (Spec (CommRingCat.of L))]
      [IsIntegral C] [IsProper (C ↘ Spec (CommRingCat.of L))]
      [RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of L))]
      (f : C ⟶ Y), f ≫ πY = (C ↘ Spec (CommRingCat.of L)) →
      ∀ D₀ : NativeRealPic Y,
        nativeRealCurveDegree L f D₀ = nativeRealCurveDegree L f (nativeRealPicPullback g D₀)) :
    ∀ (D₀ : NativeRealPic Y) (n : (Σ i, Marks i) → ℝ),
      let D : NativeRealPic Z := nativeRealPicPullback q D₀ +
        ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (E a)
      let D' : NativeRealPic Z' := nativeRealPicPullback q' D₀ +
        ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (E' a)
      ∀ (OldStrict : Prop) (InnerStrict : ι → Prop),
      (∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K))
        [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
        (f : C ⟶ Z) [IsClosedImmersion f],
        f ≫ s = p → topologicalKrullDim C = 1 →
        letI : C.Over (Spec (CommRingCat.of K)) := ⟨p⟩
        letI : IsProper (C ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper p)
        letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K)) :=
          inferInstanceAs (RelativeDimensionLE 1 p)
        0 ≤ nativeRealCurveDegree K f D ∧
        (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree K f D) ∧
        ∀ i : ι, InnerStrict i → nativeRealCurveDegree K f D = 0 →
          ∀ a : Marks i, nativeRealCurveDegree K f
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (E ⟨i,a⟩)) = 0) →
      ∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of L))
        [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
        (f : C ⟶ Z') [IsClosedImmersion f],
        f ≫ s' = p → topologicalKrullDim C = 1 →
        letI : C.Over (Spec (CommRingCat.of L)) := ⟨p⟩
        letI : IsProper (C ↘ Spec (CommRingCat.of L)) := inferInstanceAs (IsProper p)
        letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of L)) :=
          inferInstanceAs (RelativeDimensionLE 1 p)
        0 ≤ nativeRealCurveDegree L f D' ∧
        (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree L f D') ∧
        ∀ i : ι, InnerStrict i → nativeRealCurveDegree L f D' = 0 →
          ∀ a : Marks i, nativeRealCurveDegree L f
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (E' ⟨i,a⟩)) = 0 := by
  classical
  intro D₀ n D D' OldStrict InnerStrict hSource C p hInt hProper hDimLE f hClosed hf hDim
  let f₀ : C ⟶ Z := f ≫ B.hom
  let p₀ := p ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
  let _ : IsClosedImmersion f₀ := inferInstanceAs (IsClosedImmersion (f ≫ B.hom))
  have hf₀ : f₀ ≫ s = p₀ := by
    calc
      _ = f ≫ (B.hom ≫ s) := Category.assoc _ _ _
      _ = f ≫ (s' ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) :=
        congrArg (fun u : Z' ⟶ Spec (CommRingCat.of K) => f ≫ u) hGround
      _ = (f ≫ s') ≫ Spec.map (CommRingCat.ofHom e.toRingHom) :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun u : C ⟶ Spec (CommRingCat.of L) =>
        u ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) hf
  obtain ⟨hP₀,hD₀,hDeg⟩ := actual_native_real_curve_degree_field_iso K L e p f₀
  let _ : IsProper p₀ := hP₀
  let _ : RelativeDimensionLE 1 p₀ := hD₀
  let _ : C.Over (Spec (CommRingCat.of L)) := ⟨p⟩
  let _ : C.Over (Spec (CommRingCat.of K)) := ⟨p₀⟩
  let _ : IsProper (C ↘ Spec (CommRingCat.of L)) := hProper
  let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of L)) := hDimLE
  let _ : IsProper (C ↘ Spec (CommRingCat.of K)) := hP₀
  let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K)) := hD₀
  let DC : NativeRealPic Z' := nativeRealPicPullback (q' ≫ g) D₀ +
    ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (E' a)
  have hClass : nativeRealPicPullback B.hom D = DC :=
    (actual_native_real_marked_field_iso_transport K L e B s s' q (q' ≫ g)
      hGround hBase E E' hE D₀ n).1
  have hTransfer (A : NativeRealPic Z) (A' : NativeRealPic Z')
      (hA : nativeRealPicPullback B.hom A = A') :
      nativeRealCurveDegree L f A' = nativeRealCurveDegree K f₀ A := by
    calc
      _ = nativeRealCurveDegree L f (nativeRealPicPullback B.hom A) :=
        congrArg (nativeRealCurveDegree L f) hA.symm
      _ = nativeRealCurveDegree L f₀ A :=
        actual_native_real_curve_degree_pullback L f B.hom A
      _ = _ := hDeg.2 A
  have hFY : (f ≫ q') ≫ πY = p := by
    calc
      _ = f ≫ (q' ≫ πY) := Category.assoc _ _ _
      _ = f ≫ s' := congrArg (fun u : Z' ⟶ Spec (CommRingCat.of L) => f ≫ u) hq'
      _ = _ := hf
  have hBaseDegree : nativeRealCurveDegree L f (nativeRealPicPullback (q' ≫ g) D₀) =
      nativeRealCurveDegree L f (nativeRealPicPullback q' D₀) := by
    calc
      _ = nativeRealCurveDegree L f (nativeRealPicPullback q' (nativeRealPicPullback g D₀)) :=
        congrArg (fun F : NativeRealPic Y →ₗ[ℝ] NativeRealPic Z' =>
          nativeRealCurveDegree L f (F D₀)) (actual_native_real_pic_pullback_comp q' g)
      _ = nativeRealCurveDegree L (f ≫ q') (nativeRealPicPullback g D₀) :=
        actual_native_real_curve_degree_pullback L f q' (nativeRealPicPullback g D₀)
      _ = nativeRealCurveDegree L (f ≫ q') D₀ := (hInv (f ≫ q') hFY D₀).symm
      _ = _ := (actual_native_real_curve_degree_pullback L f q' D₀).symm
  have hDChange : nativeRealCurveDegree L f DC = nativeRealCurveDegree L f D' := by
    change nativeRealCurveDegree L f (nativeRealPicPullback (q' ≫ g) D₀ +
      ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (E' a)) =
        nativeRealCurveDegree L f (nativeRealPicPullback q' D₀ +
          ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (E' a))
    simp only [map_add,hBaseDegree]
  have hFinal : nativeRealCurveDegree L f D' = nativeRealCurveDegree K f₀ D :=
    hDChange.symm.trans (hTransfer D DC hClass)
  have hPrimitive (a : Σ i, Marks i) :
      nativeRealCurveDegree L f ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (E' a)) =
      nativeRealCurveDegree K f₀ ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (E a)) := by
    apply hTransfer
    simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
      Scheme.Hom.picardPullbackLinearMap_ofMul,hE a]
  obtain ⟨hN,hS,hZ⟩ := hSource p₀ f₀ hf₀ hDim
  refine ⟨hFinal.symm ▸ hN, ?_, ?_⟩
  · intro hO hn
    exact hFinal.symm ▸ (hS hO hn)
  · intro i hi h0 a
    exact (hPrimitive ⟨i,a⟩).trans (hZ i hi (hFinal.symm.trans h0) a)

end
end BiranII.NativeConjugateMarkedNefSpecialization
