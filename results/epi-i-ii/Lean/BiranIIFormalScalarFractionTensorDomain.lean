import BiranIIFormalScalarTensorDomain
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-! The actual fraction-field extension of the complete DVR.  It
is the localization of the actual scalar tensor A⊗k k[[τ]] at
the nonzero elements of the DVR.  The preceding coefficient
embedding guarantees no denominator becomes a zero divisor. -/
namespace BiranII.FormalScalarFractionTensorDomain
open BiranII.FormalScalarTensorDomain
open Algebra TensorProduct
open scoped TensorProduct nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u
variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] [IsDomain A]
local notation "B" => (PowerSeries k)
local notation "L" => (FractionRing (PowerSeries k))

theorem actual_formal_scalar_tensor_includeRight_injective :
    Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) := by
  intro x y h
  let F := nativePowerSeriesTensorMap k A
  have hRead (z : B) : F ((Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) z) =
      PowerSeries.map (algebraMap k A) z := by
    rw [Algebra.TensorProduct.includeRight_apply]
    change nativePowerSeriesTensorMap k A ((1 : A) ⊗ₜ[k] z) = _
    rw [nativePowerSeriesTensorMap,Algebra.TensorProduct.lift_tmul]
    change (PowerSeries.C (1 : A)) * PowerSeries.map (algebraMap k A) z = _
    rw [map_one,one_mul]
  apply PowerSeries.map_injective (algebraMap k A) (FaithfulSMul.algebraMap_injective k A)
  exact (hRead x).symm.trans ((congrArg F h).trans (hRead y))

theorem actual_formal_fraction_tensor_isDomain :
    IsDomain (A ⊗[k] L) := by
  let _ : IsDomain (A ⊗[k] B) := actual_powerSeries_tensor_isDomain k A
  let g : B →ₐ[k] L := IsScalarTower.toAlgHom k B L
  let F : A ⊗[k] B →ₐ[k] A ⊗[k] L := Algebra.TensorProduct.map (AlgHom.id k A) g
  let _ : Algebra (A ⊗[k] B) (A ⊗[k] L) := F.toRingHom.toAlgebra
  have hTower : algebraMap A (A ⊗[k] L) =
      (algebraMap (A ⊗[k] B) (A ⊗[k] L)).comp (algebraMap A (A ⊗[k] B)) := by
    ext x
    change (x ⊗ₜ[k] (1 : L)) = F (x ⊗ₜ[k] (1 : B))
    rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,map_one]
  let _ : IsScalarTower A (A ⊗[k] B) (A ⊗[k] L) :=
    IsScalarTower.of_algebraMap_eq' hTower
  let i : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  let M : Submonoid (A ⊗[k] B) := (nonZeroDivisors B).map i
  have hMap : (algebraMap (A ⊗[k] B) (A ⊗[k] L)).comp i.toRingHom =
      (Algebra.TensorProduct.includeRight : L →ₐ[k] A ⊗[k] L).toRingHom.comp (algebraMap B L) := by
    ext x
    change F ((1 : A) ⊗ₜ[k] x) = (1 : A) ⊗ₜ[k] (algebraMap B L x)
    exact Algebra.TensorProduct.map_tmul (AlgHom.id k A) g (1 : A) x
  let _ : IsLocalization M (A ⊗[k] L) :=
    IsLocalization.tensorProduct_tensorProduct_right k A (nonZeroDivisors B) L hMap
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (A ⊗[k] L)
    (map_le_nonZeroDivisors_of_injective i (actual_formal_scalar_tensor_includeRight_injective k A) le_rfl)

end
end BiranII.FormalScalarFractionTensorDomain
