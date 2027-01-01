import EPI.CobleDivisor

/-! Projection of every signed effective plane class on the marked sample. Its zero face consists precisely of nonnegative multiples of the sextic. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable [CharZero K] [IsAlgClosed K] {f : R K}

theorem prime_admissible (e : FieldOfDefinition →+* K) (u : Actual (site (point e)) a f)
    (p : Prime f) : Admissible a := by
  rcases prime_cases e u p with rfl|t
  · exact Or.inl ⟨1,(one_smul _ _).symm⟩
  exact Or.inr t.2

theorem actual_admissible (e : FieldOfDefinition →+* K) (u : Actual (site (point e)) a f) :
    Admissible a := by
  induction f using UniqueFactorizationMonoid.induction_on_prime generalizing a with
  | h₁ => exact (u.nz rfl).elim
  | h₂ f t =>
    rw [u.unique (actual_unit _ t)]
    exact Admissible.zero
  | h₃ g p n h ih =>
    obtain ⟨b,s⟩ := actual_exists (site (point e)) h.ne_zero
    obtain ⟨c,t⟩ := actual_exists (site (point e)) n
    rw [u.unique (s.mul t)]
    exact (prime_admissible e s h).add (ih t)

theorem effective_admissible (e : FieldOfDefinition →+* K) (h : Effective (site (point e)) a) :
    Admissible a := by
  obtain ⟨_,_,t,d,w⟩ := h.actual
  exact (actual_admissible e t).weaken d w

theorem effective_projection (e : FieldOfDefinition →+* K) (h : Effective (site (point e)) a) :
    Cone (projection a) := (effective_admissible e h).cone

theorem effective_kernel (e : FieldOfDefinition →+* K) (h : Effective (site (point e)) a) :
    projection a = 0 ↔ ∃ n : ℕ, a = n • J := (effective_admissible e h).kernel

theorem marked_projection (h : Effective (site (marked K)) a) :
    projection a = 0 ∨ 0 < (projection a).1 ∧ 0 ≤ norm (projection a) :=
  effective_projection (embed K) h

omit [CharZero K] [IsAlgClosed K] in
theorem complex_projection (h : Effective (site (marked ℂ)) a) :
    (∃ n : ℕ, a = n • J) ∨ 0 < (projection a).1 ∧ 0 ≤ norm (projection a) :=
  effective_admissible (embed ℂ) h

end
end EPI.Incidence.Coble
