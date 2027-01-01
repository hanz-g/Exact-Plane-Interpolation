module

public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import all TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections
import all TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import all TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Basic
import all TauCeti.Algebra.Category.ModuleCat.SymmetricPower.Mul

/-! Native pure affine readback. The implementation permissions match the
official graded symmetric algebra sections comparison: the sheafification
and tensor comparisons are definitionally the actual sectionwise ones.
This provider is independent of the degree-one subline map. -/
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

abbrev symPow (V : X.Modules) (n : ℕ) : X.Modules :=
  (SheafOfModules.symmetricPower X.sheaf n).obj V

/-- Pure tensors on an actual affine open multiply through the genuine
canonical section comparisons. -/
theorem actual_native_symmetric_sheaf_mul_affine
    (V : X.Modules) [V.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (i j : ℕ) (x : ((sectionsFunctor U).obj V).symmetricPower i)
    (y : ((sectionsFunctor U).obj V).symmetricPower j) :
    (show symPow V i ⊗ symPow V j ⟶ symPow V (i + j) from
      SheafOfModules.symmetricPowerMul V i j).app U
        (Functor.LaxMonoidal.μ (sectionsFunctor U) (symPow V i) (symPow V j)
          ((V.symmetricPowerSectionsIso hU i).hom x ⊗ₜ[Γ(X, U)]
            (V.symmetricPowerSectionsIso hU j).hom y)) =
      (V.symmetricPowerSectionsIso hU (i + j)).hom
        (ModuleCat.symmetricPower.mul ((sectionsFunctor U).obj V) i j (x ⊗ₜ y)) := by
  have h := congrArg (fun f ↦ PresheafOfModules.Hom.app' (R := X.presheaf) f (op U))
    (SheafOfModules.symmetricPowerUnit_mul V i j)
  have hv := ConcreteCategory.congr_hom h (TensorProduct.tmul Γ(X, U) x y)
  exact hv

end
end EPI.NativeSymmetricLineSheaf
