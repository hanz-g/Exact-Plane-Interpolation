import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Inverse

/-! A nonzero finite module over the power series ring contains a primitive element; no freeness, torsion-freeness or chosen lattice basis is needed. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open IsLocalRing
open scoped Pointwise
universe u
variable {K : Type u} [Field K]

theorem primitive_element (K : Type u) [Field K] {N : Type*} [AddCommGroup N]
    [Module (PowerSeries K) N] [Module.Finite (PowerSeries K) N] (w : N) (h : w ≠ 0) :
    ∃ v : N, ∀ x : N, (PowerSeries.X : PowerSeries K) • x ≠ v := by
  have : Nontrivial N := ⟨w,0,h⟩
  have u : (PowerSeries.X : PowerSeries K) ∈
      (Module.annihilator (PowerSeries K) N).jacobson := by
    apply Ideal.jacobson_mono bot_le
    apply maximalIdeal_le_jacobson
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span rfl
  by_contra! e
  apply Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator (M:=N) u
  symm
  apply top_unique
  intro v _
  obtain ⟨x,hx⟩ := e v
  exact ⟨x,Submodule.mem_top,hx⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
