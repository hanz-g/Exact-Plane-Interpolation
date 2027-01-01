import EPIPaperICommonSymmetricDirectionReciprocity

/-! A mixed monomial uses the first generator of the source and the second of the target -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}

open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
variable {V : ModuleCat.{u} A}


def mixedWord (b c : Module.Basis Bool A V) (a : A) (k l : ℕ) :
    homogeneousSubmodule A V (k+l) := by
  let g := SymmetricAlgebra.ι A V
  refine ⟨a • (g (c true)^k * g (b false)^l),Submodule.smul_mem _ _ ?_⟩
  rw [homogeneousSubmodule,pow_add]
  exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (LinearMap.mem_range_self g _) _)
    (Submodule.pow_mem_pow _ (LinearMap.mem_range_self g _) _)

theorem mixed_allowed (b c : Module.Basis Bool A V) (k l : ℕ) (s : Monotone u₀)
    {a : A} (p : a ∈ J ^ u₀ k) :
    (write b (k+l)).symm (mixedWord b c a k l) ∈ flag J u₀ (k+l) := by
  apply flag_of_costs
  change costs J u₀ 0 (form (algebraMap A A[X]) 1 X _)
  rw [← substPair_value,LinearEquiv.apply_symm_apply]
  change costs J u₀ 0 (substPair b 1 X
    (a • (SymmetricAlgebra.ι A V (c true)^k * SymmetricAlgebra.ι A V (b false)^l)))
  rw [Algebra.smul_def,map_mul,AlgHom.commutes,map_mul,map_pow,map_pow,
    pair_expression b (c true),substPair_basis]
  change costs J u₀ 0 (C a * (_ * (1:A[X])^l))
  rw [one_pow,mul_one,mul_comm]
  exact (costs.start p).spend_all s _ _

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
