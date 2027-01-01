import BiranIINativeNestedScalarChart
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Pullbacks

namespace BiranII.NativeNestedScalarChart.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII.NativeRelativeScalarSection
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u

/-- The actual original chart over K is canonically isomorphic to the
chart obtained by first extending to the larger countable field and then
to K. Both maps to the original affine plane and both actual marked
section points agree under this very isomorphism. -/
theorem literal_actual_native_nested_scalar_chart_coordinates_and_mark
    (R S K A : Type u) [Field R] [Field S] [Field K] [CommRing A]
    [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [Algebra R A]
    (coord : MvPolynomial (Fin 2) R →ₐ[R] A) (ρ : A →ₐ[R] R) :
    let e := Algebra.TensorProduct.cancelBaseChange R S K K A
    let ξ := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
    let cD := nativeRelativeScalarSectionCoordinates (S := K) coord
    let cN := nativeRelativeScalarSectionCoordinates (S := K)
      (nativeRelativeScalarSectionCoordinates (S := S) coord)
    let ρD := nativeRelativeScalarSectionRetraction (S := K) ρ
    let ρN := nativeRelativeScalarSectionRetraction (S := K)
      (nativeRelativeScalarSectionRetraction (S := S) ρ)
    ξ.hom ≫ Spec.map (CommRingCat.ofHom cN.toRingHom) =
      Spec.map (CommRingCat.ofHom cD.toRingHom) ∧
    Spec.map (CommRingCat.ofHom ρD.toRingHom) ≫ ξ.hom =
      Spec.map (CommRingCat.ofHom ρN.toRingHom) := by
  intro e ξ cD cN ρD ρN
  let f : CommRingCat.of (K ⊗[S] (S ⊗[R] A)) ⟶ CommRingCat.of (K ⊗[R] A) :=
    CommRingCat.ofHom e.toRingEquiv.toRingHom
  have hf : ξ.hom = Spec.map f := rfl
  have hc : e.toAlgHom.comp cN = cD :=
    actual_native_nested_scalar_chart_coordinates R S K A coord
  have hρ : ρD.comp e.toAlgHom = ρN :=
    actual_native_nested_scalar_chart_retraction R S K A ρ
  constructor
  · have hRing : CommRingCat.ofHom cN.toRingHom ≫ f = CommRingCat.ofHom cD.toRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact congrArg (fun h : MvPolynomial (Fin 2) K →ₐ[K] K ⊗[R] A => h x) hc
    rw [hf, ← Spec.map_comp, hRing]
  · have hRing : f ≫ CommRingCat.ofHom ρD.toRingHom = CommRingCat.ofHom ρN.toRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact congrArg (fun h : K ⊗[S] (S ⊗[R] A) →ₐ[K] K => h x) hρ
    rw [hf, ← Spec.map_comp, hRing]


/-- On a given original Cartesian field model, both actual scalar
extensions of the same chosen chart have the same map to the same
original surface under the canonical tensor isomorphism. -/
theorem literal_actual_native_nested_scalar_chart_same_original_map
    (R S K A : Type u) [Field R] [Field S] [Field K] [CommRing A]
    [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [Algebra R A]
    {Y₀ Y : Scheme.{u}} (a : Y ⟶ Y₀)
    (π₀ : Y₀ ⟶ Spec (.of R)) (π : Y ⟶ Spec (.of K))
    (H : IsPullback a π π₀ (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (v₀ : Spec (.of A) ⟶ Y₀)
    (vD : Spec (.of (K ⊗[R] A)) ⟶ Y)
    (vN : Spec (.of (K ⊗[S] (S ⊗[R] A))) ⟶ Y)
    (hD : vD ≫ a = Spec.map (CommRingCat.ofHom (algebraMap A (K ⊗[R] A))) ≫ v₀)
    (hN : vN ≫ a =
      Spec.map (CommRingCat.ofHom (algebraMap (S ⊗[R] A) (K ⊗[S] (S ⊗[R] A)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (S ⊗[R] A))) ≫ v₀)
    (hDπ : vD ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[R] A))))
    (hNπ : vN ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[S] (S ⊗[R] A))))) :
    let e := Algebra.TensorProduct.cancelBaseChange R S K K A
    let ξ := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
    ξ.hom ≫ vN = vD := by
  intro e ξ
  let f₁ : CommRingCat.of A ⟶ CommRingCat.of (S ⊗[R] A) :=
    CommRingCat.ofHom (algebraMap A (S ⊗[R] A))
  let f₂ : CommRingCat.of (S ⊗[R] A) ⟶ CommRingCat.of (K ⊗[S] (S ⊗[R] A)) :=
    CommRingCat.ofHom (algebraMap (S ⊗[R] A) (K ⊗[S] (S ⊗[R] A)))
  let fD : CommRingCat.of A ⟶ CommRingCat.of (K ⊗[R] A) :=
    CommRingCat.ofHom (algebraMap A (K ⊗[R] A))
  let fK : CommRingCat.of K ⟶ CommRingCat.of (K ⊗[R] A) :=
    CommRingCat.ofHom (algebraMap K (K ⊗[R] A))
  let fNK : CommRingCat.of K ⟶ CommRingCat.of (K ⊗[S] (S ⊗[R] A)) :=
    CommRingCat.ofHom (algebraMap K (K ⊗[S] (S ⊗[R] A)))
  let f : CommRingCat.of (K ⊗[S] (S ⊗[R] A)) ⟶ CommRingCat.of (K ⊗[R] A) :=
    CommRingCat.ofHom e.toRingEquiv.toRingHom
  have hf : ξ.hom = Spec.map f := rfl
  have hA : f₁ ≫ f₂ ≫ f = fD := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change e ((1 : K) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x)) = (1 : K) ⊗ₜ[R] x
    exact (Algebra.TensorProduct.cancelBaseChange_tmul R S K K A
      (1 : K) (1 : S) x).trans
      (congrArg (fun z : K => z ⊗ₜ[R] x) (one_smul S (1 : K)))
  have hK : fNK ≫ f = fK := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact e.commutes z
  have hProjA : ξ.hom ≫ Spec.map f₂ ≫ Spec.map f₁ = Spec.map fD := by
    calc
      _ = (Spec.map f ≫ Spec.map f₂) ≫ Spec.map f₁ := by
        rw [hf, Category.assoc]
      _ = Spec.map (f₂ ≫ f) ≫ Spec.map f₁ :=
        congrArg (fun b => b ≫ Spec.map f₁) (Spec.map_comp f₂ f).symm
      _ = Spec.map (f₁ ≫ f₂ ≫ f) := (Spec.map_comp f₁ (f₂ ≫ f)).symm
      _ = _ := congrArg (fun u : CommRingCat.of A ⟶ CommRingCat.of (K ⊗[R] A) =>
        Spec.map u) hA
  have hProjK : ξ.hom ≫ Spec.map fNK = Spec.map fK :=
    (congrArg (fun b => b ≫ Spec.map fNK) hf).trans
      ((Spec.map_comp fNK f).symm.trans
        (congrArg (fun b : CommRingCat.of K ⟶ CommRingCat.of (K ⊗[R] A) =>
          Spec.map b) hK))
  have hD' : vD ≫ a = Spec.map fD ≫ v₀ := hD
  have hN' : vN ≫ a = Spec.map f₂ ≫ Spec.map f₁ ≫ v₀ := hN
  have hDπ' : vD ≫ π = Spec.map fK := hDπ
  have hNπ' : vN ≫ π = Spec.map fNK := hNπ
  apply H.hom_ext
  · calc
      _ = ξ.hom ≫ (vN ≫ a) := Category.assoc _ _ _
      _ = (ξ.hom ≫ Spec.map f₂ ≫ Spec.map f₁) ≫ v₀ := by simp only [hN', Category.assoc]
      _ = Spec.map fD ≫ v₀ := congrArg (fun b => b ≫ v₀) hProjA
      _ = _ := hD'.symm
  · calc
      _ = ξ.hom ≫ (vN ≫ π) := Category.assoc _ _ _
      _ = ξ.hom ≫ Spec.map fNK := congrArg (fun b => ξ.hom ≫ b) hNπ'
      _ = Spec.map fK := hProjK
      _ = _ := hDπ'.symm

end
end BiranII.NativeNestedScalarChart.Literal
