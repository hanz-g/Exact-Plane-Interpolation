import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The actual scalar extension to formal power series of an integral
affine k-algebra has no zero divisors. This is not geometric
integrality under arbitrary field extension: the particular power
series map is injective by finite coefficientwise linear independence. -/
namespace BiranII.FormalScalarTensorDomain
open Algebra TensorProduct
open scoped TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

def nativePowerSeriesTensorMap : A ⊗[k] PowerSeries k →ₐ[k] PowerSeries A :=
  Algebra.TensorProduct.lift
    ({ toRingHom := (PowerSeries.C : A →+* PowerSeries A)
       commutes' := fun _ => PowerSeries.algebraMap_apply.symm } : A →ₐ[k] PowerSeries A)
    (PowerSeries.mapAlgHom (Algebra.ofId k A))
    (fun _a _s => Commute.all _ _)

theorem actual_powerSeries_tensor_coeff (a : A) (s : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff n (nativePowerSeriesTensorMap k A (a ⊗ₜ[k] s)) =
      (PowerSeries.coeff n s) • a := by
  rw [nativePowerSeriesTensorMap,Algebra.TensorProduct.lift_tmul]
  change PowerSeries.coeff n
    (PowerSeries.C a * PowerSeries.map (algebraMap k A) s) = _
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_map,Algebra.smul_def,mul_comm]

theorem actual_powerSeries_tensor_map_injective :
    Function.Injective (nativePowerSeriesTensorMap k A) := by
  classical
  let F := nativePowerSeriesTensorMap k A
  have hZero (x : A ⊗[k] PowerSeries k) (hx : F x = 0) : x = 0 := by
    let b := Module.Basis.ofVectorSpace k A
    obtain ⟨y,hy⟩ := TensorProduct.eq_repr_basis_left b x
    change (∑ i ∈ y.support, b i ⊗ₜ[k] y i) = x at hy
    have hSum (n : ℕ) : ∑ i ∈ y.support, (PowerSeries.coeff n (y i)) • b i = 0 := by
      have H := congrArg (fun z : A ⊗[k] PowerSeries k => PowerSeries.coeff n (F z)) hy
      change PowerSeries.coeff n
          (F (∑ i ∈ y.support, b i ⊗ₜ[k] y i)) = PowerSeries.coeff n (F x) at H
      rw [hx,map_zero,map_sum,map_sum] at H
      simpa only [F,actual_powerSeries_tensor_coeff] using H
    have hY (i : Module.Basis.ofVectorSpaceIndex k A) : y i = 0 := by
      apply PowerSeries.ext
      intro n
      rw [map_zero]
      by_cases hi : i ∈ y.support
      · exact (linearIndependent_iff'.mp b.linearIndependent)
          y.support (fun j => PowerSeries.coeff n (y j)) (hSum n) i hi
      · rw [Finsupp.notMem_support_iff.mp hi,map_zero]
    have hY0 : y = 0 := Finsupp.ext (fun i => (hY i).trans Finsupp.zero_apply.symm)
    subst y
    simpa using hy.symm
  intro x y hxy
  apply sub_eq_zero.mp
  exact hZero (x-y) (by rw [map_sub,hxy,sub_self])

theorem actual_powerSeries_tensor_isDomain [IsDomain A] :
    IsDomain (A ⊗[k] PowerSeries k) :=
  Function.Injective.isDomain (nativePowerSeriesTensorMap k A)
    (actual_powerSeries_tensor_map_injective k A)

end
end BiranII.FormalScalarTensorDomain
