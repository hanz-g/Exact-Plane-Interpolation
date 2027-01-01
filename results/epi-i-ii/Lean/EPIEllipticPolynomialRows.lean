import EPIEllipticLimitKernel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The common row and column set, and the polynomial with a given block of coefficients. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}

open scoped Classical
variable {p : Fin (n+1) → K[X]}

abbrev Index (n : ℕ) (l : ℕ → ℤ) := Σ j : Fin (n+1), Fin (len l j)

def encode (K : Type*) [Field K] (n : ℕ) (l : ℕ → ℤ) :
    (Index n l → K) →ₗ[K] (Fin (n+1) → K[X]) :=
  LinearMap.pi fun j => ∑ k : Fin (len l j),
    (monomial k.val).comp (LinearMap.proj (⟨j,k⟩ : Index n l))

theorem encode_apply (x : Index n l → K) (j : Fin (n+1)) :
    encode K n l x j = ∑ k : Fin (len l j), monomial k.val (x ⟨j,k⟩) := by
  simp [encode,LinearMap.sum_apply]

theorem recover (x : Index n l → K) (j : Fin (n+1)) (k : Fin (len l j)) :
    (encode K n l x j).coeff k.val = x ⟨j,k⟩ := by
  rw [encode_apply,finsetSum_coeff,sum_eq_single k]
  · exact coeff_monomial_same _ _
  · exact fun a _ t => coeff_monomial_of_ne _ (fun e => t (Fin.ext e.symm))
  · simp

theorem encode_small (b : Balanced n h l) (x : Index n l → K) (j : Fin (n+1)) :
    (encode K n l x j).natDegree < len l j := by
  have g : 1 ≤ len l j := by
    have := b.positive j.val (by omega)
    unfold len; omega
  rw [Nat.lt_iff_le_pred g,natDegree_le_iff_coeff_eq_zero]
  intro i t
  rw [encode_apply,finsetSum_coeff]
  exact sum_eq_zero fun k _ => coeff_monomial_of_ne _ (by omega)

theorem encode_zero {x : Index n l → K} (e : encode K n l x = 0) : x = 0 := by
  funext ⟨j,k⟩
  rw [← recover x j k,e,Pi.zero_apply,coeff_zero,Pi.zero_apply]

end
end EPI.Elliptic
