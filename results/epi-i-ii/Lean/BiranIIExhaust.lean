import BiranIICRTJet
import Mathlib.RingTheory.Noetherian.Defs

/-! Eventual exhaustion of the inner equations, without a numerical
    cutoff hypothesis in the all-degree theorem. -/
namespace BiranII
open LinearMap Module
noncomputable section
variable {K ι : Type*} [Field K] {Z : Type*} [AddCommGroup Z] [Module K Z]
  (J : ∀ j, Layer K j →ₗ[K] Z)

theorem previous_mono : Monotone (previous J) :=
  monotone_nat_of_le_succ (fun j => by rw [previous]; exact le_sup_left)

theorem previous_stable [FiniteDimensional K Z] :
    ∃ d : ℕ, ∀ e, previous J e ≤ previous J d := by
  let u : ℕ →o Submodule K Z := ⟨previous J,previous_mono J⟩
  obtain ⟨d,hd⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian K Z) u
  refine ⟨d,fun e => ?_⟩
  rcases le_total e d with h|h
  · exact previous_mono J h
  · exact (hd e h).symm.le

theorem exhaust_inner [Infinite K] [Fintype ι] (n : ι → ℕ) (p : ι → K × K)
    (hp : Function.Injective p) :
    ∃ d, previous (layerAt n p) d = ⊤ := by
  classical
  obtain ⟨d,hd⟩ := previous_stable (layerAt n p)
  refine ⟨d,eq_top_iff.mpr ?_⟩
  intro z _
  have eq : ∑ i, Pi.single i (z i) = z := Finset.univ_sum_single z
  rw [← eq]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨e,c,hc⟩ := jet_single n p hp i (z i)
  apply hd e
  rw [previous_sites]
  exact ⟨c,hc⟩
end
end BiranII
