import EPIActualQuotientWeightedCodomainFactor
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A quotient readback can be used purely by its rank consequence.
The complete native representative and injectivity requirements remain,
but no witness-valued quotient-to-submodule map is exposed to a later
geometric specialization. The second version imposes a further actual
linear comparison and target-subspace condition on the same representatives. -/
namespace EPI.ActualQuotientPredicateTransfer
set_option autoImplicit false
universe u v w x
noncomputable section

theorem quotient_finrank_le_submodule_of_representatives
    {K : Type u} {M : Type v} {N : Type w} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (p : Submodule K M) (q : M ⧸ p →ₗ[K] N) (r : M → N)
    (hq : Function.Injective q)
    (hRep : ∀ m : M, q (Submodule.Quotient.mk m) = r m)
    (S : Submodule K N) [Module.Finite K S]
    (hMem : ∀ m : M, r m ∈ S) :
    Module.finrank K (M ⧸ p) ≤ Module.finrank K S := by
  have hAll : ∀ x : M ⧸ p, q x ∈ S :=
    quotient_predicate_of_representatives p q r hRep (fun v => v ∈ S) hMem
  let e := q.codRestrict S hAll
  have he : Function.Injective e := fun a b h => hq (congrArg Subtype.val h)
  exact LinearMap.finrank_le_finrank_of_injective he

theorem quotient_finrank_le_composite_submodule_of_representatives
    {K : Type u} {M : Type v} {N : Type w} {L : Type x} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup L] [Module K L]
    (p : Submodule K M) (q : M ⧸ p →ₗ[K] N) (r : M → N)
    (hq : Function.Injective q)
    (hRep : ∀ m : M, q (Submodule.Quotient.mk m) = r m)
    (S : Submodule K N) (hMem : ∀ m : M, r m ∈ S)
    (I : S →ₗ[K] L) (hI : Function.Injective I)
    (T : Submodule K L) [Module.Finite K T]
    (hT : ∀ m : M, ∀ f : S, f.val = r m → I f ∈ T) :
    Module.finrank K (M ⧸ p) ≤ Module.finrank K T := by
  have hAll : ∀ z : M ⧸ p, q z ∈ S :=
    quotient_predicate_of_representatives p q r hRep (fun v => v ∈ S) hMem
  let e := q.codRestrict S hAll
  let F := I.comp e
  have hF : ∀ z : M ⧸ p, F z ∈ T := by
    intro z
    obtain ⟨m,rfl⟩ := Submodule.Quotient.mk_surjective p z
    exact hT m (e (Submodule.Quotient.mk m)) (hRep m)
  let A := F.codRestrict T hF
  have hA : Function.Injective A := by
    intro x y h
    exact hq (congrArg Subtype.val (hI (congrArg Subtype.val h)))
  exact LinearMap.finrank_le_finrank_of_injective hA

end
end EPI.ActualQuotientPredicateTransfer
