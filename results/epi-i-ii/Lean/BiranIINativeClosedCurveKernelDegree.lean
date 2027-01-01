import BiranIINativeRealPicardCurveReadback
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! A genuinely closed integral curve is its actual schematic kernel
subscheme. Retain both ground maps, dimension one, properness, and
the exact native real degree of every line class along the curve.
This transfers the proved original geometric generic ideal tests
to all actual closed integral curves, not just chosen ideals. -/
namespace BiranII.NativeClosedCurveKernelDegree
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_closed_curve_kernel_degree
    (k : Type u) [Field k] {C X : Scheme.{u}}
    (p : C ⟶ Spec (CommRingCat.of k)) (q : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
    (hDim : topologicalKrullDim C = 1)
    (f : C ⟶ X) [IsClosedImmersion f] (hf : f ≫ q = p) :
    let J := f.ker
    let pJ := J.subschemeι ≫ q
    ∃ (hInt : IsIntegral J.subscheme) (hP : IsProper pJ) (hD : RelativeDimensionLE 1 pJ),
      topologicalKrullDim J.subscheme = 1 ∧
      letI : C.Over (Spec (CommRingCat.of k)) := ⟨p⟩
      letI : J.subscheme.Over (Spec (CommRingCat.of k)) := ⟨pJ⟩
      letI : IsProper (C ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper p)
      letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) :=
        inferInstanceAs (RelativeDimensionLE 1 p)
      letI : IsIntegral J.subscheme := hInt
      letI : IsProper (J.subscheme ↘ Spec (CommRingCat.of k)) := hP
      letI : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of k)) := hD
      ∀ D : NativeRealPic X, nativeRealCurveDegree k f D =
        nativeRealCurveDegree k J.subschemeι D := by
  intro J pJ
  let e : C ≅ J.subscheme := asIso f.toImage
  have he : e.hom ≫ J.subschemeι = f := f.toImage_imageι
  have hg : e.hom ≫ pJ = p := by
    calc
      _ = (e.hom ≫ J.subschemeι) ≫ q := (Category.assoc _ _ _).symm
      _ = f ≫ q := congrArg (fun u : C ⟶ X => u ≫ q) he
      _ = _ := hf
  have hpJ : pJ = e.inv ≫ p := by
    calc
      _ = (e.inv ≫ e.hom) ≫ pJ := by rw [e.inv_hom_id,Category.id_comp]
      _ = e.inv ≫ (e.hom ≫ pJ) := Category.assoc _ _ _
      _ = _ := congrArg (fun u => e.inv ≫ u) hg
  have hInt : IsIntegral J.subscheme := IsIntegral.of_isIso e.hom
  have hP : IsProper pJ := hpJ.symm ▸ inferInstanceAs (IsProper (e.inv ≫ p))
  have hDimJ : topologicalKrullDim J.subscheme = 1 :=
    e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans hDim
  have hD : RelativeDimensionLE 1 pJ :=
    (relativeDimensionLE_iff_of_field pJ).2 (le_of_eq hDimJ)
  refine ⟨hInt,hP,hD,hDimJ,?_⟩
  let _ : C.Over (Spec (CommRingCat.of k)) := ⟨p⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of k)) := ⟨pJ⟩
  let _ : IsProper (C ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper p)
  let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k)) :=
    inferInstanceAs (RelativeDimensionLE 1 p)
  let _ : IsIntegral J.subscheme := hInt
  let _ : IsProper (J.subscheme ↘ Spec (CommRingCat.of k)) := hP
  let _ : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of k)) := hD
  have hIntegral (B : LineBundleClass X) : intersectionNumber k f B =
      intersectionNumber k J.subschemeι B := by
    change eulerDegree k (LineBundleClass.pullback f B) =
      eulerDegree k (LineBundleClass.pullback J.subschemeι B)
    calc
      _ = eulerDegree k (LineBundleClass.pullback (e.hom ≫ J.subschemeι) B) :=
        congrArg (fun u : C ⟶ X => eulerDegree k (LineBundleClass.pullback u B)) he.symm
      _ = eulerDegree k (LineBundleClass.pullback e.hom (LineBundleClass.pullback J.subschemeι B)) :=
        congrArg (eulerDegree k) (LineBundleClass.pullback_comp _ _ _).symm
      _ = _ := LineBundleClass.eulerDegree_pullback_of_isIso e.hom hg _
  have hLin : nativeRealCurveDegree k f = nativeRealCurveDegree k J.subschemeι := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a B
    change nativeRealCurveDegree k f (a ⊗ₜ[ℤ] Additive.ofMul B.toMul) =
      nativeRealCurveDegree k J.subschemeι (a ⊗ₜ[ℤ] Additive.ofMul B.toMul)
    rw [actual_native_real_curve_degree_tmul,actual_native_real_curve_degree_tmul,hIntegral]
  intro D
  exact congrArg (fun L : NativeRealPic X →ₗ[ℝ] ℝ => L D) hLin

end
end BiranII.NativeClosedCurveKernelDegree
