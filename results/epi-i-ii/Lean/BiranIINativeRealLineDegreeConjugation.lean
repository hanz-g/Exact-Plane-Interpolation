import BiranIINativeRealPicardCurveReadback

/-! Equality of actual integral line degrees, on the same native
proper integral curve, implies equality on the entire real Picard
tensor. The morphism is fixed before the all-line hypothesis; no
finite numerical basis or independently chosen automorphism. -/
namespace BiranII.NativeRealLineDegreeConjugation
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_real_line_degree_conjugation
    (k : Type u) [Field k] {C X : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
    (f : C ⟶ X) (g : X ⟶ X)
    (hLine : ∀ L : LineBundleClass X,
      LineBundleClass.eulerDegree k (LineBundleClass.pullback f L) =
        LineBundleClass.eulerDegree k
          (LineBundleClass.pullback f (LineBundleClass.pullback g L))) :
    ∀ D : NativeRealPic X,
      nativeRealCurveDegree k f D =
        nativeRealCurveDegree k f (nativeRealPicPullback g D) := by
  have hIntegral (L : LineBundleClass X) :
      intersectionNumber k f L = intersectionNumber k (f ≫ g) L := by
    change LineBundleClass.eulerDegree k (LineBundleClass.pullback f L) =
      LineBundleClass.eulerDegree k (LineBundleClass.pullback (f ≫ g) L)
    simpa only [LineBundleClass.pullback_comp] using hLine L
  have hLin : nativeRealCurveDegree k f = nativeRealCurveDegree k (f ≫ g) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r a
    change nativeRealCurveDegree k f (r ⊗ₜ[ℤ] Additive.ofMul a.toMul) =
      nativeRealCurveDegree k (f ≫ g) (r ⊗ₜ[ℤ] Additive.ofMul a.toMul)
    calc
      _ = r * (intersectionNumber k f a.toMul : ℝ) :=
        actual_native_real_curve_degree_tmul k f r a.toMul
      _ = r * (intersectionNumber k (f ≫ g) a.toMul : ℝ) :=
        congrArg (fun x : ℤ => r * (x : ℝ)) (hIntegral a.toMul)
      _ = _ := (actual_native_real_curve_degree_tmul k (f ≫ g) r a.toMul).symm
  intro D
  calc
    _ = nativeRealCurveDegree k (f ≫ g) D :=
      congrArg (fun L : NativeRealPic X →ₗ[ℝ] ℝ => L D) hLin
    _ = _ := (actual_native_real_curve_degree_pullback k f g D).symm

end
end BiranII.NativeRealLineDegreeConjugation
