import BiranIIInterpolation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/-! Degree and length accounting for an actual restriction map once its
kernel and the two marked jet defects have been identified. No Riemann–Roch
axiom, maximal rank hypothesis, or replacement of the geometric restriction
map by the evaluation map enters the statement. -/
namespace BiranII.WeightedRestrictionRankFromJetEquivalences
open LinearMap
set_option autoImplicit false
noncomputable section
universe u v w x y z
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι]

theorem marked_jet_kernel_length_eq_columns_cokernel (n : ι → ℕ) (p : ι → k × k)
    (d : ℕ) :
    Module.finrank k (LinearMap.ker (BiranII.atSites n p d)) + BiranII.jetLength n =
      BiranII.tri d + Module.finrank k (BiranII.Targets k n ⧸ LinearMap.range (BiranII.atSites n p d)) := by
  let f := BiranII.atSites n p d
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range f).finrank_quotient_add_finrank
  rw [BiranII.lower_dimension] at h₁
  rw [BiranII.target_dimension] at h₂
  change Module.finrank k (LinearMap.ker f) + BiranII.jetLength n =
    BiranII.tri d + Module.finrank k (BiranII.Targets k n ⧸ LinearMap.range f)
  omega

variable {V : Type w} {W : Type x} {B : Type y} {C : Type z}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

theorem actual_restriction_rank_from_marked_jet_equivalences
    (res : V →ₗ[k] W) (n : ι → ℕ) (p : ι → k × k) (d : ℕ)
    (eV : V ≃ₗ[k] LinearMap.ker (BiranII.atSites n p d))
    (eB : B ≃ₗ[k] LinearMap.ker res)
    (eC : C ≃ₗ[k] (BiranII.Targets k n ⧸ LinearMap.range (BiranII.atSites n p d))) :
    Module.finrank k (LinearMap.range res) + Module.finrank k B + BiranII.jetLength n =
      BiranII.tri d + Module.finrank k C := by
  let _ : Module.Finite k V := Module.Finite.of_injective eV.toLinearMap eV.injective
  have hres := res.finrank_range_add_finrank_ker
  have hj := marked_jet_kernel_length_eq_columns_cokernel n p d
  have hV := eV.finrank_eq
  have hB := eB.finrank_eq
  have hC := eC.finrank_eq
  omega

end
end BiranII.WeightedRestrictionRankFromJetEquivalences
