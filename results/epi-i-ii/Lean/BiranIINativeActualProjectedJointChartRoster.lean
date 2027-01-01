import BiranIINativeActualEnlargedChartPoint
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! The whole actual generic labeled roster projects to the same
enlarged coefficient model. Each projected chart coefficient is the
actual canonical readback of that original mark, and the full joint
AI remains over precisely the same enlarged field. Distinctness is
preserved by the genuine Cartesian square and literal ground arrows. -/
namespace BiranII.NativeActualProjectedJointChartRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeRelativeScalarSection BiranII.NativeActualEnlargedChartPoint
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u w v

theorem actual_native_projected_joint_chart_roster
    (R S K F : Type u) [Field R] [Field S] [Field K] [Field F]
    [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [Algebra K F]
    {Y Y₁ : Scheme.{u}} (π : Y ⟶ Spec (.of K)) (π₁ : Y₁ ⟶ Spec (.of S))
    (a₁ : Y ⟶ Y₁)
    (H₁ : IsPullback a₁ π π₁ (Spec.map (CommRingCat.ofHom (algebraMap S K))))
    (ι : Type w) (Marks : ι → Type v)
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (coord₀ : ∀ i, MvPolynomial (Fin 2) R →ₐ[R] A i)
    (vD : ∀ i, Spec (.of (K ⊗[R] (A i))) ⟶ Y)
    (v₁ : ∀ i, Spec (.of (S ⊗[R] (A i))) ⟶ Y₁)
    (vN : ∀ i, Spec (.of (K ⊗[S] (S ⊗[R] (A i)))) ⟶ Y)
    (hVN : ∀ i, vN i ≫ a₁ =
      Spec.map (CommRingCat.ofHom (algebraMap (S ⊗[R] (A i))
        (K ⊗[S] (S ⊗[R] (A i))))) ≫ v₁ i)
    (hSame : ∀ i,
      (Scheme.Spec.mapIso
        (Algebra.TensorProduct.cancelBaseChange R S K K (A i)).toRingEquiv.toCommRingCatIso.op).hom
        ≫ vN i = vD i)
    (m : (Σ i, Marks i) → (Spec (.of F) ⟶ Y))
    (Q : ∀ a : Σ i, Marks i, K ⊗[R] (A a.1) →ₐ[K] F)
    (hRead : ∀ a, m a = Spec.map (CommRingCat.ofHom (Q a).toRingHom) ≫ vD a.1)
    (hGround : ∀ a, m a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F)))
    (hDistinct : Function.Injective m)
    (hAI : let _ : Algebra S F := ((algebraMap K F).comp (algebraMap S K)).toAlgebra
      AlgebraicIndependent S (fun a : (Σ i, Marks i) × Fin 2 =>
        Q a.1 (nativeRelativeScalarSectionCoordinates (S := K) (coord₀ a.1.1) (MvPolynomial.X a.2)))) :
    let _ : Algebra S F := ((algebraMap K F).comp (algebraMap S K)).toAlgebra
    let Q₁ (a : Σ i, Marks i) := nativeActualEnlargedChartPoint R S K F (A a.1) (Q a)
    (∀ a, m a ≫ a₁ = Spec.map (CommRingCat.ofHom (Q₁ a).toRingHom) ≫ v₁ a.1) ∧
    AlgebraicIndependent S (fun a : (Σ i, Marks i) × Fin 2 =>
      Q₁ a.1 (nativeRelativeScalarSectionCoordinates (S := S) (coord₀ a.1.1) (MvPolynomial.X a.2))) ∧
    Function.Injective (fun a => m a ≫ a₁) := by
  let _ : Algebra S F := ((algebraMap K F).comp (algebraMap S K)).toAlgebra
  let Q₁ (a : Σ i, Marks i) := nativeActualEnlargedChartPoint R S K F (A a.1) (Q a)
  have hRead₁ (a : Σ i, Marks i) :
      m a ≫ a₁ = Spec.map (CommRingCat.ofHom (Q₁ a).toRingHom) ≫ v₁ a.1 :=
    actual_native_enlarged_chart_point_model_arrow R S K F (A a.1) (Q a)
      a₁ (m a) (vD a.1) (v₁ a.1) (vN a.1) (hRead a) (hVN a.1) (hSame a.1)
  have hEq :
      (fun a : (Σ i, Marks i) × Fin 2 =>
        Q₁ a.1 (nativeRelativeScalarSectionCoordinates (S := S) (coord₀ a.1.1) (MvPolynomial.X a.2))) =
      (fun a : (Σ i, Marks i) × Fin 2 =>
        Q a.1 (nativeRelativeScalarSectionCoordinates (S := K) (coord₀ a.1.1) (MvPolynomial.X a.2))) := by
    funext a
    exact actual_native_enlarged_chart_point_coordinate R S K F (A a.1.1) (Q a.1) (coord₀ a.1.1) a.2
  have hAI₁ : AlgebraicIndependent S (fun a : (Σ i, Marks i) × Fin 2 =>
      Q₁ a.1 (nativeRelativeScalarSectionCoordinates (S := S) (coord₀ a.1.1) (MvPolynomial.X a.2))) := by
    rw [hEq]
    exact hAI
  refine ⟨hRead₁,hAI₁,?_⟩
  intro x y hxy
  apply hDistinct
  apply H₁.hom_ext
  · exact hxy
  · exact (hGround x).trans (hGround y).symm

end
end BiranII.NativeActualProjectedJointChartRoster
