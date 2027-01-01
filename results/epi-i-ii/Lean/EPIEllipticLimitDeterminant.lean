import EPIEllipticEvaluationKernel

/-! The square limiting Fourier matrix is nonsingular above a linear period threshold, simultaneously for b−1 and b. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}

open scoped Classical
variable {p : Fin (n+1) → K[X]}

def limiting (n : ℕ) (N : ℤ) (l : ℕ → ℤ) (Λ ξ : K) :
    Matrix (Index n l) (Index n l) K :=
  (LinearMap.toMatrix' (limitMap n N l Λ ξ)).transpose

theorem limiting_det [CharZero K] (b : Balanced n h l) (e : 2*N = n+h)
    (v : AbsoluteValue K ℝ) (t : 1+n*v ξ < v Λ) :
    (limiting n N l Λ ξ).det ≠ 0 := by
  rw [limiting,Matrix.det_transpose,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro x y w
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at w
  exact limit_injective b e v t w

theorem determinant_pair [CharZero K] {a x : ℤ} {z : ℝ} (g : Tests a x n z)
    (v : AbsoluteValue K ℝ) {Λ' : K}
    (u : 1+n*v ξ < v Λ) (w : 1+(n+1:ℝ)*v ξ < v Λ') :
    (limiting n (n-x) (lower a x n z) Λ ξ).det ≠ 0 ∧
    (limiting (n+1) (n+1-x) (higher a x n z) Λ' ξ).det ≠ 0 := by
  have h := g.squares
  exact ⟨limiting_det h.small (by omega) v u,
    limiting_det h.large (by omega) v (by simpa using w)⟩

end
end EPI.Elliptic
