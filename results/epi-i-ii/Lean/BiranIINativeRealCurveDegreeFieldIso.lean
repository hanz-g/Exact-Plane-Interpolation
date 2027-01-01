import BiranIINativeRealPicardCurveReadback
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-! Original II Proposition 2.1: same native integral curve over the
canonical prime residue field and the original algebraically closed
field identified by an actual field isomorphism. The ground change
uses the identity Cartesian curve square and official Euler
base-change, then extends its exact integral intersection equality
to the entire native real Picard tensor. No historic local object
or new geometric assumption. -/
namespace BiranII.NativeRealCurveDegreeFieldIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_real_curve_degree_field_iso
    (k kP : Type u) [Field k] [Field kP] (e : k ≃+* kP)
    {C X : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of kP))
    [IsProper p] [IsIntegral C] [RelativeDimensionLE 1 p]
    (f : C ⟶ X) :
    let u := Spec.map (CommRingCat.ofHom e.toRingHom)
    let p₀ := p ≫ u
    ∃ (hP₀ : IsProper p₀) (hD₀ : RelativeDimensionLE 1 p₀),
      letI : C.Over (Spec (CommRingCat.of kP)) := ⟨p⟩
      letI : C.Over (Spec (CommRingCat.of k)) := ⟨p₀⟩
      letI : IsProper (C ↘ Spec (CommRingCat.of kP)) := inferInstanceAs (IsProper p)
      letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of kP)) :=
        inferInstanceAs (RelativeDimensionLE 1 p)
      letI : IsProper (C ↘ Spec (CommRingCat.of k)) := hP₀
      letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) := hD₀
      (∀ B : LineBundleClass X, intersectionNumber kP f B = intersectionNumber k f B) ∧
      ∀ D : NativeRealPic X, nativeRealCurveDegree kP f D = nativeRealCurveDegree k f D := by
  intro u p₀
  let _ : Algebra k kP := e.toRingHom.toAlgebra
  let _ : IsIso u :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso e).hom))
  have hP₀ : IsProper p₀ := inferInstanceAs (IsProper (p ≫ u))
  have hD₀ : RelativeDimensionLE 1 p₀ :=
    (relativeDimensionLE_iff_of_field p₀).2
      ((relativeDimensionLE_iff_of_field p).1 inferInstance)
  refine ⟨hP₀,hD₀,?_⟩
  let _ : C.Over (Spec (CommRingCat.of kP)) := ⟨p⟩
  let _ : C.Over (Spec (CommRingCat.of k)) := ⟨p₀⟩
  let _ : IsProper (C ↘ Spec (CommRingCat.of kP)) := inferInstanceAs (IsProper p)
  let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of kP)) :=
    inferInstanceAs (RelativeDimensionLE 1 p)
  let _ : IsProper (C ↘ Spec (CommRingCat.of k)) := hP₀
  let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) := hD₀
  let _ : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace p₀
  let _ : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated p₀
  have H : IsPullback (𝟙 C) p p₀ (Spec.map (CommRingCat.ofHom (algebraMap k kP))) := by
    change IsPullback (𝟙 C) p p₀ u
    exact IsPullback.of_horiz_isIso ⟨Category.id_comp p₀⟩
  have hIntegral (B : LineBundleClass X) : intersectionNumber kP f B = intersectionNumber k f B := by
    change eulerDegree kP (LineBundleClass.pullback f B) =
      eulerDegree k (LineBundleClass.pullback f B)
    have h := LineBundleClass.eulerDegree_pullback (k := k) (K := kP) (X := C) (Y := C) (g := 𝟙 C) H (LineBundleClass.pullback f B)
    rw [LineBundleClass.pullback_id] at h
    exact h
  have hLin : nativeRealCurveDegree kP f = nativeRealCurveDegree k f := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r a
    change nativeRealCurveDegree kP f (r ⊗ₜ[ℤ] Additive.ofMul a.toMul) =
      nativeRealCurveDegree k f (r ⊗ₜ[ℤ] Additive.ofMul a.toMul)
    calc
      _ = r * (intersectionNumber kP f a.toMul : ℝ) :=
        actual_native_real_curve_degree_tmul kP f r a.toMul
      _ = r * (intersectionNumber k f a.toMul : ℝ) :=
        congrArg (fun x : ℤ => r * (x : ℝ)) (hIntegral a.toMul)
      _ = _ := (actual_native_real_curve_degree_tmul k f r a.toMul).symm
  exact ⟨hIntegral,fun D => congrArg (fun L : NativeRealPic X →ₗ[ℝ] ℝ => L D) hLin⟩

end
end BiranII.NativeRealCurveDegreeFieldIso
