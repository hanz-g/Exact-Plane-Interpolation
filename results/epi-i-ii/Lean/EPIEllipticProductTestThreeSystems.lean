import EPIEllipticProductTestTransport

/-! A row of any length is controlled by two quadratic pencils and just one further space, of degree three or four according to parity. -/
namespace EPI.Elliptic.ProductTest
noncomputable section
set_option autoImplicit false
open LinearMap Module
open scoped Pointwise
variable {S R : Type*} [Field S] [CommRing R] [Algebra S R]
  {U V P W : Submodule S R} {a b : R} {d : ℕ}

variable {x N : ℕ} {Q : ℕ → Submodule S R} {T B : ℕ → ℕ → Submodule S R}
    (h : ArrayData x N Q T B) {i j : ℕ}
include h

theorem ArrayData.origin (e : B d 0 = T d 0) (p : 3 ≤ d) (k : ℕ)
    (u : d+2*k ≤ N) : B (d+2*k) 0 = T (d+2*k) 0 := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact h.advance (ih (by omega)) (by omega) (by omega) (by omega) (by decide : 0 ≤ 1)

theorem ArrayData.row (e : B N 0 = T N 0) (p : 3 ≤ N)
    (k : i ≤ x+N) : B N i = T N i := by
  induction i with
  | zero => exact e
  | succ i ih => exact h.next (ih (by omega)) p le_rfl k

def initial (N : ℕ) := 3 + (N-3)%2

theorem ArrayData.seed (p : 3 ≤ N) (e : B (initial N) 0 ≤ T (initial N) 0)
    (k : i ≤ x+N) : B N i = T N i := by
  have r : 3 ≤ initial N := by unfold initial;omega
  have l : initial N ≤ N := by unfold initial;omega
  have a := h.rankT (initial N) 0 r (by omega)
  let _ : Module.Finite S (T (initial N) 0) := Module.finite_of_finrank_pos (by omega)
  have g := Submodule.eq_of_le_of_finrank_eq e ((h.rankB _ _ r (by omega) (by omega)).trans a.symm)
  have v : initial N + 2*((N-3)/2) = N := by unfold initial;omega
  have y := h.origin g r ((N-3)/2) v.le
  rw [v] at y
  exact h.row y p k

end
end EPI.Elliptic.ProductTest
