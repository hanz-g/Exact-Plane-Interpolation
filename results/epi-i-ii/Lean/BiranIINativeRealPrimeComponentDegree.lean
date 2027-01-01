import BiranIINativeRealCurveDegreeFieldIso

/-! Original II Proposition 2.1 actual central-component degree
receiver. Given the precise prime-to-selected component isomorphism
from the strict schematic roster, and the exact selected-to-marked
model isomorphism from the original outer/inner class readback,
transport one actual closed integral curve and its native degree to
that same original marked k-surface. Preserve its ground map and
zero detectors. No reselected component or numerical replacement. -/
namespace BiranII.NativeRealPrimeComponentDegree
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback BiranII.NativeRealCurveDegreeFieldIso
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_real_prime_component_degree
    (k kP : Type u) [Field k] [Field kP] (e : k ≃+* kP)
    {C P S B G : Scheme.{u}}
    (p : C ⟶ Spec (CommRingCat.of kP))
    [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
    (qP : P ⟶ Spec (CommRingCat.of kP))
    (qS : S ⟶ Spec (CommRingCat.of k))
    (qB : B ⟶ Spec (CommRingCat.of k))
    (jP : P ⟶ G) (jS : S ⟶ G)
    (v : P ≅ S) (w : S ≅ B)
    (f : C ⟶ P) [IsClosedImmersion f]
    (hBase : f ≫ qP = p)
    (hGround : v.hom ≫ qS = qP ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
    (hModel : w.hom ≫ qB = qS)
    (hAmbient : v.hom ≫ jS = jP) :
    let p₀ := p ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
    let fB := f ≫ v.hom ≫ w.hom
    ∃ (hP₀ : IsProper p₀) (hD₀ : RelativeDimensionLE 1 p₀),
      IsClosedImmersion fB ∧ fB ≫ qB = p₀ ∧
      letI : C.Over (Spec (CommRingCat.of kP)) := ⟨p⟩
      letI : C.Over (Spec (CommRingCat.of k)) := ⟨p₀⟩
      letI : IsProper (C ↘ Spec (CommRingCat.of kP)) := inferInstanceAs (IsProper p)
      letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of kP)) :=
        inferInstanceAs (RelativeDimensionLE 1 p)
      letI : IsProper (C ↘ Spec (CommRingCat.of k)) := hP₀
      letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) := hD₀
      (∀ (Drel : NativeRealPic G) (Dmodel : NativeRealPic B),
        nativeRealPicPullback jS Drel = nativeRealPicPullback w.hom Dmodel →
        nativeRealCurveDegree kP (f ≫ jP) Drel = nativeRealCurveDegree k fB Dmodel) ∧
      ∀ Ddet : NativeRealPic G, nativeRealPicPullback jS Ddet = 0 →
        nativeRealCurveDegree kP (f ≫ jP) Ddet = 0 := by
  intro p₀ fB
  obtain ⟨hP₀,hD₀,_hIntegral,hField⟩ :=
    actual_native_real_curve_degree_field_iso k kP e p (f ≫ jP)
  refine ⟨hP₀,hD₀,inferInstanceAs (IsClosedImmersion (f ≫ v.hom ≫ w.hom)),?_,?_⟩
  · calc
      _ = f ≫ (v.hom ≫ (w.hom ≫ qB)) := by
        change (f ≫ v.hom ≫ w.hom) ≫ qB = _
        simp only [Category.assoc]
      _ = f ≫ (v.hom ≫ qS) :=
        congrArg (fun g : S ⟶ Spec (CommRingCat.of k) => f ≫ (v.hom ≫ g)) hModel
      _ = f ≫ (qP ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) :=
        congrArg (fun g : P ⟶ Spec (CommRingCat.of k) => f ≫ g) hGround
      _ = (f ≫ qP) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := (Category.assoc _ _ _).symm
      _ = _ :=
        congrArg (fun g : C ⟶ Spec (CommRingCat.of kP) => g ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) hBase
  · let _ : C.Over (Spec (CommRingCat.of kP)) := ⟨p⟩
    let _ : C.Over (Spec (CommRingCat.of k)) := ⟨p₀⟩
    let _ : IsProper (C ↘ Spec (CommRingCat.of kP)) := inferInstanceAs (IsProper p)
    let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of kP)) :=
      inferInstanceAs (RelativeDimensionLE 1 p)
    let _ : IsProper (C ↘ Spec (CommRingCat.of k)) := hP₀
    let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) := hD₀
    have hComp : f ≫ jP = (f ≫ v.hom) ≫ jS := by
      calc
        _ = f ≫ (v.hom ≫ jS) := congrArg (fun g : P ⟶ G => f ≫ g) hAmbient.symm
        _ = _ := (Category.assoc _ _ _).symm
    have hDegree (Drel : NativeRealPic G) (Dmodel : NativeRealPic B)
        (hClass : nativeRealPicPullback jS Drel = nativeRealPicPullback w.hom Dmodel) :
        nativeRealCurveDegree kP (f ≫ jP) Drel = nativeRealCurveDegree k fB Dmodel := by
      calc
        _ = nativeRealCurveDegree k (f ≫ jP) Drel := hField Drel
        _ = nativeRealCurveDegree k ((f ≫ v.hom) ≫ jS) Drel :=
          congrArg (fun g : C ⟶ G => nativeRealCurveDegree k g Drel) hComp
        _ = nativeRealCurveDegree k (f ≫ v.hom) (nativeRealPicPullback jS Drel) :=
          (actual_native_real_curve_degree_pullback k (f ≫ v.hom) jS Drel).symm
        _ = nativeRealCurveDegree k (f ≫ v.hom) (nativeRealPicPullback w.hom Dmodel) :=
          congrArg (nativeRealCurveDegree k (f ≫ v.hom)) hClass
        _ = nativeRealCurveDegree k ((f ≫ v.hom) ≫ w.hom) Dmodel :=
          actual_native_real_curve_degree_pullback k (f ≫ v.hom) w.hom Dmodel
        _ = _ := congrArg (fun g : C ⟶ B => nativeRealCurveDegree k g Dmodel)
          (Category.assoc f v.hom w.hom)
    have hZero (Ddet : NativeRealPic G) (hz : nativeRealPicPullback jS Ddet = 0) :
        nativeRealCurveDegree kP (f ≫ jP) Ddet = 0 := by
      calc
        _ = nativeRealCurveDegree kP ((f ≫ v.hom) ≫ jS) Ddet :=
          congrArg (fun g : C ⟶ G => nativeRealCurveDegree kP g Ddet) hComp
        _ = nativeRealCurveDegree kP (f ≫ v.hom) (nativeRealPicPullback jS Ddet) :=
          (actual_native_real_curve_degree_pullback kP (f ≫ v.hom) jS Ddet).symm
        _ = nativeRealCurveDegree kP (f ≫ v.hom) 0 :=
          congrArg (nativeRealCurveDegree kP (f ≫ v.hom)) hz
        _ = _ := map_zero _
    exact ⟨hDegree,hZero⟩

end
end BiranII.NativeRealPrimeComponentDegree
