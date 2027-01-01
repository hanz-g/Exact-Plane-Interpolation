module

public import EPINativeSymmetricSheafPureAffine
public import EPINativeSymmetricOneUnit
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import all EPINativeSymmetricSheafPureAffine
import all TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections
import all TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import all TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import all TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Basic

/-! Thin scheme application of the actual pure affine product and the
generic degree-one unit comparison, to the image of an actual sheaf map. -/
public section
namespace EPI.NativeSymmetricLineSheaf
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}}

@[expose] def actual_native_symmetric_line_sheaf_mul {L V : X.Modules} (j : L ⟶ V) (n : ℕ) :
    symPow V n ⊗ L ⟶ symPow V (n + 1) :=
  (symPow V n ◁ (j ≫ (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app V)) ≫
    SheafOfModules.symmetricPowerMul V n 1

theorem actual_native_symmetric_one_affine
    (V : X.Modules) [V.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (v : (sectionsFunctor U).obj V) :
    (show V ⟶ symPow V 1 from (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app V).app U v =
      (V.symmetricPowerSectionsIso hU 1).hom
        ((ModuleCat.symmetricPower.iso₁ ((sectionsFunctor U).obj V)).inv v) :=
  actual_native_symmetric_one_unit_app (R := X.sheaf) V (op U) v

theorem actual_native_symmetric_line_sheaf_mul_affine
    {L V : X.Modules} [V.IsQuasicoherent] (j : L ⟶ V)
    {U : X.Opens} (hU : IsAffineOpen U) (n : ℕ) (e : Γ(L, U))
    (x : ((sectionsFunctor U).obj V).symmetricPower n) :
    (actual_native_symmetric_line_sheaf_mul j n).app U
        (tmulRight (symPow V n) (L := L) (U := U) e
          (show Γ(symPow V n, U) from (V.symmetricPowerSectionsIso hU n).hom x)) =
      (V.symmetricPowerSectionsIso hU (n + 1)).hom
        (ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj V) n 1
          (x ⊗ₜ (ModuleCat.symmetricPower.iso₁ ((sectionsFunctor U).obj V)).inv (j.app U e))) := by
  let a : V ⟶ symPow V 1 := (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app V
  let b : symPow V n ⊗ symPow V 1 ⟶ symPow V (n + 1) :=
    SheafOfModules.symmetricPowerMul V n 1
  let z : Γ(symPow V n, U) := (V.symmetricPowerSectionsIso hU n).hom x
  let y := (ModuleCat.symmetricPower.iso₁ ((sectionsFunctor U).obj V)).inv (j.app U e)
  let w : Γ(symPow V 1, U) := (V.symmetricPowerSectionsIso hU 1).hom y
  have hw := whiskerLeft_app_tmulRight (symPow V n) (j ≫ a) e z
  have ha : (j ≫ a).app U e = w :=
    actual_native_symmetric_one_affine V hU (j.app U e)
  have h₀ : (actual_native_symmetric_line_sheaf_mul j n).app U
        (tmulRight (symPow V n) (L := L) e z) =
      b.app U ((symPow V n ◁ (j ≫ a)).app U (tmulRight (symPow V n) (L := L) e z)) := rfl
  have hlast : b.app U (tmulRight (symPow V n) (L := symPow V 1) w z) =
      (V.symmetricPowerSectionsIso hU (n + 1)).hom
        (ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj V) n 1 (x ⊗ₜ y)) :=
    actual_native_symmetric_sheaf_mul_affine V hU n 1 x y
  exact h₀.trans ((congrArg (fun t ↦ b.app U t) hw).trans
    ((congrArg (fun t ↦ b.app U (tmulRight (symPow V n) (L := symPow V 1) t z)) ha).trans hlast))

end
end EPI.NativeSymmetricLineSheaf
