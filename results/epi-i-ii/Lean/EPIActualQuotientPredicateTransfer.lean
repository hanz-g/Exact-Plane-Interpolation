import Mathlib.LinearAlgebra.Quotient.Basic

/-! Generic predicate descent on a linear quotient. No scheme or Coble data. -/
namespace EPI.ActualQuotientPredicateTransfer
set_option autoImplicit false
universe u v w

theorem quotient_predicate_of_representatives
    {K : Type u} {M : Type v} {N : Type w} [Field K]
    [AddCommGroup M] [Module K M] (p : Submodule K M)
    (f : M ⧸ p → N) (g : M → N)
    (he : ∀ m : M, f (Submodule.Quotient.mk m) = g m)
    (P : N → Prop) (h : ∀ m, P (g m)) : ∀ x, P (f x) := by
  intro x
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective p x
  exact (congrArg P ((congrArg f hm).symm.trans (he m))).mpr (h m)

end EPI.ActualQuotientPredicateTransfer
