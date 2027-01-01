import BiranIINativeAlgClosedIntegralFieldExtension
import BiranIINativeOriginalClosedCurveFieldDegree
import BiranIINativeRealPicardCurveReadback
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! Actual arbitrary field extension of a closed integral curve over an
algebraically closed ground, through the native comap ideal on the same
Cartesian ambient scheme. Its properness and dimension one and every
real degree are retained, with the two actual native ground maps. -/
namespace BiranII.NativeAlgClosedClosedIdealFieldExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeAlgClosedIntegralFieldExtension BiranII.NativeOriginalClosedCurveFieldDegree
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_algclosed_closed_ideal_field_extension
    (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {Z ZK : Scheme.{u}} (s : Z ⟶ Spec (CommRingCat.of k)) [IsProper s]
    (sK : ZK ⟶ Spec (CommRingCat.of K)) (g : ZK ⟶ Z)
    (H : IsPullback g sK s (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (J : Z.IdealSheafData) [IsIntegral J.subscheme]
    (hDim : topologicalKrullDim J.subscheme = 1) :
    let I := J.comap g
    let pJ := J.subschemeι ≫ s
    let pI := I.subschemeι ≫ sK
    ∃ (hInt : IsIntegral I.subscheme) (hP : IsProper pI) (hD : RelativeDimensionLE 1 pI),
      topologicalKrullDim I.subscheme = 1 ∧
      letI : J.subscheme.Over (Spec (CommRingCat.of k)) := ⟨pJ⟩
      letI : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pI⟩
      letI : IsProper (J.subscheme ↘ Spec (CommRingCat.of k)) :=
        inferInstanceAs (IsProper (J.subschemeι ≫ s))
      letI : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of k)) :=
        (relativeDimensionLE_iff_of_field pJ).2 (le_of_eq hDim)
      letI : IsIntegral I.subscheme := hInt
      letI : IsProper (I.subscheme ↘ Spec (CommRingCat.of K)) := hP
      letI : RelativeDimensionLE 1 (I.subscheme ↘ Spec (CommRingCat.of K)) := hD
      ∀ D : NativeRealPic Z, nativeRealCurveDegree K (I.subschemeι ≫ g) D =
        nativeRealCurveDegree k J.subschemeι D := by
  intro I pJ pI
  let _ : IsProper pJ := inferInstanceAs (IsProper (J.subschemeι ≫ s))
  let v : I.subscheme ⟶ J.subscheme := subschemeMap I J g (J.le_map_comap g)
  have hPB : IsPullback v pI pJ (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    isPullback_subschemeMap_of_eq (show I = J.comap g from rfl) H
  let _ : IsIntegral (pullback pJ (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    actual_native_algclosed_integral_field_extension k K pJ
  have hInt : IsIntegral I.subscheme := IsIntegral.of_isIso hPB.isoPullback.inv
  have hP : IsProper pI := MorphismProperty.of_isPullback (P := @IsProper) hPB inferInstance
  have hDimI : topologicalKrullDim I.subscheme = 1 :=
    hPB.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
      ((topologicalKrullDim_pullback_Spec_map_of_field (K := k) (L := K) pJ).trans hDim)
  have hD : RelativeDimensionLE 1 pI :=
    (relativeDimensionLE_iff_of_field pI).2 (le_of_eq hDimI)
  refine ⟨hInt,hP,hD,hDimI,?_⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of k)) := ⟨pJ⟩
  let _ : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pI⟩
  let _ : IsProper (J.subscheme ↘ Spec (CommRingCat.of k)) := inferInstanceAs (IsProper pJ)
  let _ : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of k)) :=
    (relativeDimensionLE_iff_of_field pJ).2 (le_of_eq hDim)
  let _ : IsIntegral I.subscheme := hInt
  let _ : IsProper (I.subscheme ↘ Spec (CommRingCat.of K)) := hP
  let _ : RelativeDimensionLE 1 (I.subscheme ↘ Spec (CommRingCat.of K)) := hD
  have hLine (A : LineBundleClass Z) : intersectionNumber K (I.subschemeι ≫ g) A =
      intersectionNumber k J.subschemeι A :=
    actual_native_original_closed_curve_field_degree k K s sK g H J I rfl A
  have hLin : nativeRealCurveDegree K (I.subschemeι ≫ g) =
      nativeRealCurveDegree k J.subschemeι := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a B
    change nativeRealCurveDegree K (I.subschemeι ≫ g) (a ⊗ₜ[ℤ] Additive.ofMul B.toMul) =
      nativeRealCurveDegree k J.subschemeι (a ⊗ₜ[ℤ] Additive.ofMul B.toMul)
    rw [actual_native_real_curve_degree_tmul,actual_native_real_curve_degree_tmul,hLine]
  intro D
  exact congrArg (fun F : NativeRealPic Z →ₗ[ℝ] ℝ => F D) hLin

end
end BiranII.NativeAlgClosedClosedIdealFieldExtension
