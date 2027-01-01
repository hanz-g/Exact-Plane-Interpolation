import EPIEllipticPolynomialRows

/-! The limiting matrix in I (5.8)–(5.9), transposed and applied to row coefficients. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}

open scoped Classical
variable {p : Fin (n+1) → K[X]}

def readColumn (N : ℤ) (l : ℕ → ℤ) (ξ : K) (i : Fin (n+1)) (x : K) :
    (Fin (n+1) → K[X]) →ₗ[K] K :=
  let E := fun j : Fin (n+1) =>
    (leval x).comp (LinearMap.proj j : (Fin (n+1) → K[X]) →ₗ[K] K[X])
  if Second N l i then E i + (i.val*ξ) • E (prev i) else E i

theorem readColumn_apply (p : Fin (n+1) → K[X]) (x : K) :
    readColumn N l ξ i x p = (column N l ξ p i).eval x := by
  by_cases e : Second N l i <;> simp [readColumn,column,e,joined_eval]

def evaluate (n : ℕ) (N : ℤ) (l : ℕ → ℤ) (Λ ξ : K) :
    (Fin (n+1) → K[X]) →ₗ[K] (Index n l → K) :=
  LinearMap.pi fun c =>
    let i := c.1
    let k := c.2.val
    if Tied N l i then
      if k+1 = len l i then
        readColumn N l ξ i (len l i:K) +
          Λ⁻¹ • readColumn N l ξ i.rev (-(len l i.rev:K))
      else readColumn N l ξ i (2*((k:K)+1) - len l i)
    else readColumn N l ξ i (2*(k:K)+1-len l i)

theorem evaluate_at (p : Fin (n+1) → K[X]) (j : Fin (n+1)) (k : Fin (len l j)) :
    evaluate n N l Λ ξ p ⟨j,k⟩ =
      if Tied N l j then
        if k.val+1 = len l j then
          (column N l ξ p j).eval (len l j:K) +
            Λ⁻¹ * (column N l ξ p j.rev).eval (-(len l j.rev:K))
        else (column N l ξ p j).eval (2*((k.val:K)+1) - len l j)
      else (column N l ξ p j).eval (2*(k.val:K)+1-len l j) := by
  by_cases t : Tied N l j
  · by_cases u : k.val+1 = len l j <;> simp [evaluate,t,u,readColumn_apply]
  · simp [evaluate,t,readColumn_apply]

end
end EPI.Elliptic
