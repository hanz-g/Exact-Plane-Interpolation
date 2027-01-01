import EPIActualQuotientPredicateTransfer

/-! Generic codomain factor of a quotient map. All geometric data
remain outside this module; exact representative formula and injection
are delivered in one step, without dependent quotient elimination. -/
namespace EPI.ActualQuotientPredicateTransfer
set_option autoImplicit false
universe u v w x

theorem quotient_codomain_factor_of_representatives
    {K : Type u} {M : Type v} {W : Type w} {N : Type x} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]
    [AddCommGroup N] [Module K N] (p : Submodule K M)
    (q : M ⧸ p →ₗ[K] W) (g : M → W)
    (he : ∀ m : M, q (Submodule.Quotient.mk m) = g m)
    (R : W →ₗ[K] N) (S : Submodule K N)
    (hq : Function.Injective q) (hR : Function.Injective R)
    (hmem : ∀ m : M, R (g m) ∈ S) :
    ∃ e : M ⧸ p →ₗ[K] S, Function.Injective e ∧
      ∀ m : M, (e (Submodule.Quotient.mk m)).val = R (g m) := by
  let C := R.comp q
  have hC : ∀ z : M ⧸ p, C z ∈ S :=
    quotient_predicate_of_representatives p q g he (fun w => R w ∈ S) hmem
  let e := C.codRestrict S hC
  refine ⟨e, fun a b h => hq (hR (congrArg Subtype.val h)), ?_⟩
  intro m
  exact congrArg R (he m)

end EPI.ActualQuotientPredicateTransfer
