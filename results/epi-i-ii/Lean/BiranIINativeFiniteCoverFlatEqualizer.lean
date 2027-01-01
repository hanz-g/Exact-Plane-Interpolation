import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Pi
import BiranIINativeLinearKernelCokernelSquare
/-! Finite-cover equalizer scalar extension, as a precise algebraic
consumer of the actual chart-section scalar readbacks. The field
extension preserves the kernel by the pinned flat equalizer theorem.
The comparison on each pure tensor is explicit. -/
namespace BiranII.NativeFiniteCoverFlatEqualizer
open TensorProduct
open BiranII.NativeLinearKernelCokernelSquare
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u v w x y z
variable (k L : Type u) [Field k] [Field L] [Algebra k L]
variable {ι : Type v} {κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (V : ι → Type x) (W : κ → Type y) (V' : ι → Type z) (W' : κ → Type z)
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
variable [∀ i, AddCommGroup (V' i)] [∀ i, Module L (V' i)]
variable [∀ j, AddCommGroup (W' j)] [∀ j, Module L (W' j)]
theorem actual_native_finite_cover_flat_equalizer
    (d : (∀ i, V i) →ₗ[k] ∀ j, W j) (d' : (∀ i, V' i) →ₗ[L] ∀ j, W' j)
    (eV : ∀ i, L ⊗[k] V i ≃ₗ[L] V' i)
    (eW : ∀ j, L ⊗[k] W j ≃ₗ[L] W' j)
    (h : ∀ (a : L) (v : ∀ i, V i),
      d' (fun i => eV i (a ⊗ₜ[k] v i)) = fun j => eW j (a ⊗ₜ[k] d v j)) :
    ∃ e : L ⊗[k] LinearMap.ker d ≃ₗ[L] LinearMap.ker d',
      ∀ (a : L) (v : LinearMap.ker d) i, (e (a ⊗ₜ[k] v)).val i =
        eV i (a ⊗ₜ[k] v.val i) := by
  let _ : Module.Free k L := Module.Free.of_divisionRing k L
  let _ : Module.Flat k L := Module.Flat.of_free
  let EV := (TensorProduct.piRight k L L V).trans (LinearEquiv.piCongrRight eV)
  let EW := (TensorProduct.piRight k L L W).trans (LinearEquiv.piCongrRight eW)
  let dd := AlgebraTensorModule.lTensor L L d
  have hSq (t : L ⊗[k] (∀ i, V i)) : EW (dd t) = d' (EV t) := by
    refine TensorProduct.inductionOn t ?_ ?_
    · intro a v
      change (fun j => eW j (a ⊗ₜ[k] d v j)) =
        d' (fun i => eV i (a ⊗ₜ[k] v i))
      exact (h a v).symm
    · intro t₁ t₂ h₁ h₂
      simp only [map_add,h₁,h₂]
  let E₀ := LinearMap.tensorKerEquiv L L d
  let E₁ := nativeLinearKernelEquivOfSquare dd d' EV EW hSq
  refine ⟨E₀.trans E₁,?_⟩
  intro a v i
  change ((E₁ (E₀ (a ⊗ₜ[k] v))).val) i = _
  have hRead := actual_native_linear_kernel_square dd d' EV EW hSq (E₀ (a ⊗ₜ[k] v))
  have hT : (E₀ (a ⊗ₜ[k] v)).val = a ⊗ₜ[k] v.val := by
    change (LinearMap.tensorKerEquiv L L d (a ⊗ₜ[k] v)).val = a ⊗ₜ[k] v.val
    simp only [LinearMap.tensorKerEquiv_apply,LinearMap.tensorKer_tmul]
  refine (congrFun hRead i).trans ?_
  rw [hT]
  simp only [EV,LinearEquiv.trans_apply,TensorProduct.piRight_apply,TensorProduct.piRightHom_tmul,
    LinearEquiv.piCongrRight_apply]
end
end BiranII.NativeFiniteCoverFlatEqualizer
