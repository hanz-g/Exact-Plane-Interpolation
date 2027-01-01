import EPI.CriteriaEnergy

/-! Both even modifications and either odd modification, block by block.
Clipping a decreased direction cannot spoil the squared norm comparison. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

theorem clip_sq (k : ℕ) : 4*k^2 ≤ (k-1+k)^2 + 4*k := by
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.succ_sub_one]
    nlinarith

theorem clip_one (k : ℕ) : k^2 ≤ (k-1)^2 + 2*k := by
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.succ_sub_one]
    nlinarith

theorem flip_energy (w y : Orders) :
    energy (combine w y) = energy (combine y w) := by
  simp only [energy,combine,Nat.add_comm w.l y.l,Nat.add_comm w.p y.p,
    Nat.add_comm w.q y.q,Nat.add_comm w.r y.r]

variable {K : Type*} [Field K] (o : Cluster K)

theorem larger :
    4*energy o.orders ≤ energy (combine o.orders.up o.orders) ∧
      energy o.orders ≤ energy o.orders.up := by
  have a := central o
  unfold near at a
  have x := clip_sq o.orders.p
  have y := clip_sq o.orders.q
  have z := clip_sq o.orders.r
  have b := clip_one o.orders.p
  have c := clip_one o.orders.q
  have d := clip_one o.orders.r
  simp only [energy,combine,Orders.up]
  constructor <;> linarith

theorem even_projection (e : o.v.core.even = true)
    (r s : Prop) [Decidable r] [Decidable s] :
    4*original o.v ≤ energy (combine
      (if r then o.orders.up else o.orders) (if s then o.orders.up else o.orders)) := by
  rw [base_energy _ e]
  obtain ⟨a,b⟩ := larger o
  split_ifs
  · rw [energy_same];omega
  · exact a
  · rw [flip_energy]; exact a
  · rw [energy_same]

theorem odd_projection (e : o.v.core.even = false) (h : 4 ≤ o.v.core.h)
    (r s : Prop) [Decidable r] [Decidable s] (a : ¬(r ∧ s)) :
    4*original o.v ≤ energy (combine
      (if r then o.orders.up else o.orders) (if s then o.orders.down else o.orders)) := by
  have b := odd_energy o e
  have t := (larger o).1
  split_ifs
  · exact (a ⟨by assumption,by assumption⟩).elim
  · omega
  · exact (cancel_odd o e h).le
  · rw [energy_same]; omega

end
end EPI.Quartet.Criteria
