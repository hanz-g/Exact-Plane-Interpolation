import BiranIIFatPoints
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Stabilisation of the descending filtration of the outer sections. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (F : ∀ j, V →ₗ[K] Layer K j)

theorem order_anti : Antitone (orderFlag F) :=
  antitone_nat_of_succ_le (fun j => by rw [orderFlag]; exact inf_le_left)

theorem order_stable [FiniteDimensional K V] :
    ∃ d, ∀ e, orderFlag F d ≤ orderFlag F e := by
  classical
  let P (r : ℕ) := ∃ j, finrank K (orderFlag F j) = r
  have h : ∃ r, P r := ⟨_,0,rfl⟩
  obtain ⟨d,hd⟩ := Nat.find_spec h
  refine ⟨d,fun e => ?_⟩
  rcases le_total e d with l|l
  · exact order_anti F l
  · have u : finrank K (orderFlag F d) ≤ finrank K (orderFlag F e) :=
      hd.le.trans (Nat.find_min' h ⟨e,rfl⟩)
    exact (Submodule.eq_of_le_of_finrank_le (order_anti F l) u).ge

theorem outer_truncation [FiniteDimensional K V]
    (h : ∀ v, (∀ j, v ∈ orderFlag F j) → v = 0) :
    ∃ d, orderFlag F d = ⊥ := by
  obtain ⟨d,hd⟩ := order_stable F
  refine ⟨d,eq_bot_iff.mpr ?_⟩
  intro v hv
  rw [Submodule.mem_bot]; exact (h v (fun e => hd e hv))

end
end BiranII
