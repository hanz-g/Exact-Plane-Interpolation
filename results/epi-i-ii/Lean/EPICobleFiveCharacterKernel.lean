import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Lean.Elab.Tactic.Omega

/-! Five-character separation without a numerical Fourier determinant.
The five distinct scalars may be the actual fifth roots of the original
sextic roster. No rank is computed. This statement is independent of
the eventual signed rectangle entries and uses all five translates. -/
noncomputable section
namespace EPI.CobleFiveCharacterKernel
open scoped Polynomial BigOperators
open Polynomial
set_option autoImplicit false
universe u v w
variable (K : Type u) [Field K]

theorem five_character_coefficients_zero (rho a : Fin 5 → K)
    (hrho : Function.Injective rho)
    (h : ∀ j, ∑ i : Fin 5, rho j ^ i.val * a i = 0) :
    ∀ i, a i=0 := by
  classical
  let p : K[X] := ∑ i : Fin 5, Polynomial.monomial i.val (a i)
  have hdeg : p.natDegree≤4 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  have heval (j : Fin 5) : p.eval (rho j)=0 := by
    dsimp [p]
    rw [Polynomial.eval_finsetSum]
    simpa only [Polynomial.eval_monomial,mul_comm] using h j
  have hp : p=0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hrho heval
      (by simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hdeg)
  intro i
  have hcoeff := congrArg (fun f : K[X] => f.coeff i.val) hp
  change (∑ j : Fin 5, Polynomial.monomial j.val (a j)).coeff i.val=0 at hcoeff
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hcoeff
  · simpa only [Polynomial.coeff_monomial,Finsupp.single_eq_same] using hcoeff
  · intro j _ hj
    rw [Polynomial.coeff_monomial,Finsupp.single_eq_of_ne]
    exact fun h => hj (Fin.ext h.symm)

variable {C : Fin 5 → Type v} {R : Type w}
variable (B : ∀ i : Fin 5, (C i → K) →ₗ[K] (R → K))

def fiveCharacterRows (rho : Fin 5 → K) :
    (∀ i : Fin 5, C i → K) →ₗ[K] (Fin 5 × R → K) :=
  LinearMap.pi (fun r => ∑ i : Fin 5, (rho r.1)^i.val •
    ((LinearMap.proj r.2).comp ((B i).comp (LinearMap.proj i))))

theorem fiveCharacterRows_apply (rho : Fin 5 → K) (x : ∀ i : Fin 5, C i → K)
    (j : Fin 5) (r : R) :
    fiveCharacterRows K B rho x (j,r)=∑ i : Fin 5, rho j ^ i.val * B i (x i) r := by
  simp only [fiveCharacterRows,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul]

theorem five_character_rows_zero_iff (rho : Fin 5 → K) (hrho : Function.Injective rho)
    (x : ∀ i : Fin 5, C i → K) :
    fiveCharacterRows K B rho x=0 ↔ ∀ i, B i (x i)=0 := by
  constructor
  · intro h i
    funext r
    apply five_character_coefficients_zero K rho (fun k => B k (x k) r) hrho _ i
    intro j
    rw [← fiveCharacterRows_apply K B rho x j r,h]
    rfl
  · intro h
    funext r
    rw [fiveCharacterRows_apply K B rho x r.1 r.2]
    apply Finset.sum_eq_zero
    intro i _
    rw [h i,Pi.zero_apply,mul_zero]

def fiveCharacterKernelEquiv (rho : Fin 5 → K) (hrho : Function.Injective rho) :
    LinearMap.ker (fiveCharacterRows K B rho) ≃ₗ[K] (∀ i : Fin 5, LinearMap.ker (B i)) where
  toFun x i := ⟨x.val i,LinearMap.mem_ker.mpr
    ((five_character_rows_zero_iff K B rho hrho x.val).mp (LinearMap.mem_ker.mp x.property) i)⟩
  invFun x := ⟨fun i => (x i).val, LinearMap.mem_ker.mpr
    ((five_character_rows_zero_iff K B rho hrho _).mpr (fun i => LinearMap.mem_ker.mp (x i).property))⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by funext i; apply Subtype.ext; rfl
  map_add' x y := by funext i; apply Subtype.ext; rfl
  map_smul' a x := by funext i; apply Subtype.ext; rfl

theorem five_character_kernel_finrank (rho : Fin 5 → K) (hrho : Function.Injective rho)
    [∀ i : Fin 5, Fintype (C i)] :
    Module.finrank K (LinearMap.ker (fiveCharacterRows K B rho)) =
      ∑ i : Fin 5, Module.finrank K (LinearMap.ker (B i)) := by
  rw [(fiveCharacterKernelEquiv K B rho hrho).finrank_eq,Module.finrank_pi_fintype]

end EPI.CobleFiveCharacterKernel
