import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
/-! The actual native ideal product insertion needed by the spatial first-order
section proof, with no curve, cohomology, or rank inputs. -/
namespace EPI.NativeProjectedClosedJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

private theorem twoIdealInclusionsRigid {C : Type*} [Category C] [MonoidalCategory C]
    (V A B : C) (f : A ⟶ 𝟙_ C) (g : B ⟶ 𝟙_ C) (m : A ⊗ A ⟶ B)
    (hm : m ≫ g = (f ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom) :
    ((V ⊗ A) ◁ f ≫ (ρ_ (V ⊗ A)).hom) ≫ (V ◁ f ≫ (ρ_ V).hom) =
      ((α_ V A A).hom ≫ V ◁ m) ≫ (V ◁ g ≫ (ρ_ V).hom) := by
  let i : V ⊗ A ⟶ V := V ◁ f ≫ (ρ_ V).hom
  let t : (V ⊗ A) ⊗ A ⟶ V ⊗ A := (V ⊗ A) ◁ f ≫ (ρ_ (V ⊗ A)).hom
  let μ : (V ⊗ A) ⊗ A ⟶ V ⊗ B := (α_ V A A).hom ≫ V ◁ m
  have hNat : ((V ◁ f) ⊗ₘ f) ≫ (α_ V (𝟙_ C) (𝟙_ C)).hom =
      (α_ V A A).hom ≫ V ◁ (f ⊗ₘ f) := by
    simpa only [id_tensorHom] using associator_naturality (𝟙 V) f f
  have hLeft : t ≫ i = (α_ V A A).hom ≫ V ◁ ((f ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom) ≫
      (ρ_ V).hom := by
    calc
      _ = ((V ◁ f) ⊗ₘ f) ≫ (ρ_ (V ⊗ (𝟙_ C))).hom ≫ (ρ_ V).hom := by
        simp only [t,i,Category.assoc,tensorHom_def'_assoc,rightUnitor_naturality_assoc]
      _ = (((V ◁ f) ⊗ₘ f) ≫ (α_ V (𝟙_ C) (𝟙_ C)).hom) ≫ V ◁ (ρ_ (𝟙_ C)).hom ≫ (ρ_ V).hom := by
        simp only [rightUnitor_tensor_hom,Category.assoc]
      _ = ((α_ V A A).hom ≫ V ◁ (f ⊗ₘ f)) ≫ V ◁ (ρ_ (𝟙_ C)).hom ≫ (ρ_ V).hom :=
        congrArg (fun u : (V ⊗ A) ⊗ A ⟶ V ⊗ ((𝟙_ C) ⊗ (𝟙_ C)) =>
          u ≫ V ◁ (ρ_ (𝟙_ C)).hom ≫ (ρ_ V).hom) hNat
      _ = _ := by simp only [Category.assoc,whiskerLeft_comp,unitors_equal]
  have hRight : μ ≫ (V ◁ g ≫ (ρ_ V).hom) =
      (α_ V A A).hom ≫ V ◁ ((f ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ V).hom := by
    calc
      _ = (α_ V A A).hom ≫ V ◁ (m ≫ g) ≫ (ρ_ V).hom := by
        simp only [μ,Category.assoc,whiskerLeft_comp]
      _ = _ := congrArg (fun u : A ⊗ A ⟶ (𝟙_ C) =>
        (α_ V A A).hom ≫ V ◁ u ≫ (ρ_ V).hom) hm
  exact hLeft.trans hRight.symm

/-- The actual product inclusion is the composite of two canonical ideal-tensor
inclusions. This uses the official ideal multiplication preserving the true
inclusion, rather than an arbitrary tensor isomorphism or a pointwise rank. -/
theorem actual_native_double_ideal_inclusion {X : Scheme.{u}} (V : X.Modules)
    (J H : X.IdealSheafData) (h : J*J = H) :
    let f : J.sheaf ⟶ 𝟙_ X.Modules := J.sheafιUnit
    let i : V ⊗ J.sheaf ⟶ V := V ◁ f ≫ (ρ_ V).hom
    let t : (V ⊗ J.sheaf) ⊗ J.sheaf ⟶ V ⊗ J.sheaf :=
      (V ⊗ J.sheaf) ◁ f ≫ (ρ_ (V ⊗ J.sheaf)).hom
    let μ : (V ⊗ J.sheaf) ⊗ J.sheaf ⟶ V ⊗ H.sheaf :=
      (α_ V J.sheaf J.sheaf).hom ≫ V ◁ (J.sheafMul J ≫ eqToHom (congrArg sheaf h))
    t ≫ i = μ ≫ (V ◁ H.sheafιUnit ≫ (ρ_ V).hom) := by
  let U : X.Modules := 𝟙_ X.Modules
  let A := J.sheaf
  let f : A ⟶ U := J.sheafιUnit
  let m : A ⊗ A ⟶ H.sheaf := J.sheafMul J ≫ eqToHom (congrArg sheaf h)
  have hProd : m ≫ H.sheafιUnit = (f ⊗ₘ f) ≫ (λ_ U).hom :=
    (Category.assoc _ _ _).trans
      ((congrArg (J.sheafMul J ≫ ·) (eqToHom_sheafιUnit h)).trans
        (J.sheafMul_sheafι J))
  exact twoIdealInclusionsRigid (C := X.Modules) V A H.sheaf f H.sheafιUnit m hProd

end
end EPI.NativeProjectedClosedJet
