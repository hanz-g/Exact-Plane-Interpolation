import EPIEllipticProductTestCancel

/-! Transfer along one row of the array of line bundles using multiplication and cancellation. Only the target pencil has to be known to generate. -/
namespace EPI.Elliptic.ProductTest
noncomputable section
set_option autoImplicit false
open LinearMap Module
open scoped Pointwise
variable {S R : Type*} [Field S] [CommRing R] [Algebra S R]
  {U V P W : Submodule S R} {a b : R} {d : ℕ}

/-- The row of degree d has indices 0 through x+d. The initial degree is 3.
Only multiplication by the two quadratic bundles is used. -/
structure ArrayData (x N : ℕ) (Q : ℕ → Submodule S R)
    (T B : ℕ → ℕ → Submodule S R) : Prop where
  rankT : ∀ d i, 3 ≤ d → d ≤ N+4 → finrank S (T d i) = d
  rankB : ∀ d i, 3 ≤ d → d ≤ N+2 → i ≤ x+d → finrank S (B d i) = d
  product : ∀ j d i, j ≤ 1 → 3 ≤ d → Q j * T d i = T (d+2) (i+j)
  multiply : ∀ j d i, j ≤ 1 → 3 ≤ d → d+2 ≤ N+2 → i ≤ x+d →
    Q j * B d i ≤ B (d+2) (i+j)
  generates : ∃ a b, Q 0 = Submodule.span S {a,b} ∧ IsUnit a

variable {x N : ℕ} {Q : ℕ → Submodule S R} {T B : ℕ → ℕ → Submodule S R}
    (h : ArrayData x N Q T B) {i j : ℕ}

include h

theorem ArrayData.advance (e : B d i = T d i) (g : 3 ≤ d) (r : d+2 ≤ N+2)
    (k : i ≤ x+d) (u : j ≤ 1) : B (d+2) (i+j) = T (d+2) (i+j) := by
  have t := h.rankT (d+2) (i+j) (by omega) (by omega)
  have y := h.rankB (d+2) (i+j) (by omega) r (by omega)
  let _ : Module.Finite S (B (d+2) (i+j)) := Module.finite_of_finrank_pos (by omega)
  have m := h.multiply j d i u g r k
  rw [e,h.product j d i u g] at m
  exact (Submodule.eq_of_le_of_finrank_eq m (t.trans y.symm)).symm

theorem ArrayData.next (e : B d i = T d i) (g : 3 ≤ d) (u : d ≤ N)
    (k : i < x+d) : B d (i+1) = T d (i+1) := by
  obtain ⟨a,b,v,z⟩ := h.generates
  have m := h.multiply 0 d (i+1) (by decide) g (by omega) k
  rw [Nat.add_zero,h.advance e g (by omega) k.le (by decide : 1 ≤ 1)] at m
  have y := h.product 0 d (i+1) (by decide) g
  rw [Nat.add_zero] at y
  have t := h.rankT d (i+1) g (by omega)
  let _ : Module.Finite S (T d (i+1)) := Module.finite_of_finrank_pos (by omega)
  apply Submodule.eq_of_le_of_finrank_eq _ ((h.rankB _ _ g (by omega) k).trans t.symm)
  apply cancel y.le v z t (h.rankT _ _ (by omega) (by omega)) _ m
  rw [h.product 0 _ _ (by decide) (by omega),h.rankT _ _ (by omega) (by omega)]

end
end EPI.Elliptic.ProductTest
