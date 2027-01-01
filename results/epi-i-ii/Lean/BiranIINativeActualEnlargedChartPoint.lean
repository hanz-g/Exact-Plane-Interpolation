import BiranIINativeNestedScalarChart
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! The actual generic field point read on the original scalar chart
is read on the enlarged model chart using exactly the canonical
nested tensor comparison. Both actual chart coefficient values on
the two axes and the actual point on the model are preserved. No
new generic point or evaluation is chosen. -/
namespace BiranII.NativeActualEnlargedChartPoint
open AlgebraicGeometry CategoryTheory BiranII.NativeRelativeScalarSection
open BiranII.NativeNestedScalarChart
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (R S K F A : Type u) [Field R] [Field S] [Field K] [Field F] [CommRing A]
  [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [Algebra R A] [Algebra K F]

def nativeActualEnlargedChartPoint (Q : K ⊗[R] A →ₐ[K] F) :
    let _ : Algebra S F := ((algebraMap K F).comp (algebraMap S K)).toAlgebra
    (S ⊗[R] A) →ₐ[S] F := by
  let _ : Algebra S F := ((algebraMap K F).comp (algebraMap S K)).toAlgebra
  change (S ⊗[R] A) →ₐ[S] F
  let e := Algebra.TensorProduct.cancelBaseChange R S K K A
  let inc : S ⊗[R] A →+* K ⊗[S] (S ⊗[R] A) := Algebra.TensorProduct.includeRightRingHom
  let qRing : S ⊗[R] A →+* F := Q.toRingHom.comp (e.toRingEquiv.toRingHom.comp inc)
  refine { toRingHom := qRing, commutes' := ?_ }
  intro s
  change Q (e ((1 : K) ⊗ₜ[S] (s ⊗ₜ[R] (1 : A)))) = algebraMap S F s
  rw [Algebra.TensorProduct.cancelBaseChange_tmul,Algebra.smul_def,mul_one]
  exact Q.commutes (algebraMap S K s)

theorem actual_native_enlarged_chart_point_coordinate
    (Q : K ⊗[R] A →ₐ[K] F) (coord : MvPolynomial (Fin 2) R →ₐ[R] A) (j : Fin 2) :
    let _ : Algebra S F := ((algebraMap K F).comp (algebraMap S K)).toAlgebra
    nativeActualEnlargedChartPoint R S K F A Q
      (nativeRelativeScalarSectionCoordinates (S := S) coord (MvPolynomial.X j)) =
      Q (nativeRelativeScalarSectionCoordinates (S := K) coord (MvPolynomial.X j)) := by
  let _ : Algebra S F := ((algebraMap K F).comp (algebraMap S K)).toAlgebra
  let e := Algebra.TensorProduct.cancelBaseChange R S K K A
  change Q (e ((1 : K) ⊗ₜ[S]
    (nativeRelativeScalarSectionCoordinates (S := S) coord (MvPolynomial.X j)))) =
      Q (nativeRelativeScalarSectionCoordinates (S := K) coord (MvPolynomial.X j))
  rw [actual_native_relative_scalar_section_coordinates_X (S := S) coord j,
    actual_native_relative_scalar_section_coordinates_X (S := K) coord j,
    Algebra.TensorProduct.cancelBaseChange_tmul,one_smul]

theorem actual_native_enlarged_chart_point_model_arrow
    (Q : K ⊗[R] A →ₐ[K] F)
    {Y Y₁ : Scheme.{u}} (a₁ : Y ⟶ Y₁)
    (q : Spec (.of F) ⟶ Y)
    (vD : Spec (.of (K ⊗[R] A)) ⟶ Y)
    (v₁ : Spec (.of (S ⊗[R] A)) ⟶ Y₁)
    (vN : Spec (.of (K ⊗[S] (S ⊗[R] A))) ⟶ Y)
    (hQ : q = Spec.map (CommRingCat.ofHom Q.toRingHom) ≫ vD)
    (hVN : vN ≫ a₁ =
      Spec.map (CommRingCat.ofHom (algebraMap (S ⊗[R] A) (K ⊗[S] (S ⊗[R] A)))) ≫ v₁)
    (hSame :
      (Scheme.Spec.mapIso (Algebra.TensorProduct.cancelBaseChange R S K K A).toRingEquiv.toCommRingCatIso.op).hom ≫
        vN = vD) :
    let _ : Algebra S F := ((algebraMap K F).comp (algebraMap S K)).toAlgebra
    q ≫ a₁ =
      Spec.map (CommRingCat.ofHom (nativeActualEnlargedChartPoint R S K F A Q).toRingHom) ≫ v₁ := by
  let _ : Algebra S F := ((algebraMap K F).comp (algebraMap S K)).toAlgebra
  let e := Algebra.TensorProduct.cancelBaseChange R S K K A
  let ξ := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  let f : CommRingCat.of (K ⊗[S] (S ⊗[R] A)) ⟶ CommRingCat.of (K ⊗[R] A) :=
    CommRingCat.ofHom e.toRingEquiv.toRingHom
  let g : CommRingCat.of (S ⊗[R] A) ⟶ CommRingCat.of (K ⊗[S] (S ⊗[R] A)) :=
    CommRingCat.ofHom (algebraMap (S ⊗[R] A) (K ⊗[S] (S ⊗[R] A)))
  let l : CommRingCat.of (K ⊗[R] A) ⟶ CommRingCat.of F := CommRingCat.ofHom Q.toRingHom
  let q₁ : CommRingCat.of (S ⊗[R] A) ⟶ CommRingCat.of F :=
    CommRingCat.ofHom (nativeActualEnlargedChartPoint R S K F A Q).toRingHom
  have hf : ξ.hom = Spec.map f := rfl
  have hRing : g ≫ f ≫ l = q₁ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Q (e ((1 : K) ⊗ₜ[S] x)) = nativeActualEnlargedChartPoint R S K F A Q x
    rfl
  have hMap : (Spec.map l ≫ ξ.hom) ≫ Spec.map g = Spec.map q₁ := by
    calc
      _ = Spec.map (f ≫ l) ≫ Spec.map g := by rw [hf,Spec.map_comp]
      _ = Spec.map (g ≫ f ≫ l) := (Spec.map_comp g (f ≫ l)).symm
      _ = _ := congrArg (fun z : CommRingCat.of (S ⊗[R] A) ⟶ CommRingCat.of F => Spec.map z) hRing
  have hVN' : vN ≫ a₁ = Spec.map g ≫ v₁ := hVN
  change q ≫ a₁ = Spec.map q₁ ≫ v₁
  calc
    _ = (Spec.map l ≫ (ξ.hom ≫ vN)) ≫ a₁ := by rw [hSame]; exact congrArg (fun z => z ≫ a₁) hQ
    _ = (Spec.map l ≫ ξ.hom) ≫ (vN ≫ a₁) := by simp only [Category.assoc]
    _ = ((Spec.map l ≫ ξ.hom) ≫ Spec.map g) ≫ v₁ := by simp only [hVN', Category.assoc]
    _ = _ := congrArg (fun z => z ≫ v₁) hMap

end
end BiranII.NativeActualEnlargedChartPoint
