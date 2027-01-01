import EPI.DirectionsOrders

/-! For the original orders the unrestricted term is exactly divisibility
by the forced powers. Lowering adds the three edge factors to the new row. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap
namespace Cluster
variable (o : Cluster K)

theorem loose_eq (j : ℕ) : o.loose j = o.orders.rowSpace o j := by
  by_cases a : j < o.v.l
  · rw [loose,ite_eq_right (fun h => a.ne h.2),allowed,Diagram.target,ite_eq_left a,
      Orders.rowSpace,ite_eq_left (show j < o.orders.l from a)]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
  have e : o.orders.rowSpace o (o.v.l+t) =
      multiple (o.v.G o.a o.b o.c o.d t) (forms K (o.v.rest t)) := by
    rw [Orders.rowSpace,ite_eq_right (show ¬ o.v.l+t < o.orders.l from a)]
    simp only [orders,Nat.add_sub_cancel_left]
    rfl
  rw [e,loose,allowed,Diagram.target_add,Diagram.part,Diagram.tailSpace]
  by_cases h : t = 0 ∧ o.v.core.even = true
  · obtain ⟨rfl,b⟩ := h
    have c : o.v.core.h = 2*o.v.core.b := by
      cases h : o.v.core <;> simp [h,Core.even,Core.h,Core.b] at b ⊢
    rw [ite_eq_left ⟨b,rfl⟩,Diagram.rest_zero,c]
    rfl
  · rw [ite_eq_right h,ite_eq_right (by simp;tauto)]

theorem raised_row : o.orders.up.rowSpace o o.v.l = ⊥ := by
  rw [Orders.rowSpace,ite_eq_left (show o.v.l < o.orders.up.l from Nat.lt_succ_self _)]

theorem lowered_row :
    o.orders.down.rowSpace o (o.v.l-1) = o.v.insertRow o.a o.b o.c o.d := by
  have e : o.v.l-1 - o.orders.down.deg 0 = o.v.core.h-4 := by
    simp only [Diagram.l,Orders.deg,Orders.down,orders,Nat.sub_zero]
    omega
  rw [Orders.rowSpace,ite_eq_right (by change ¬ o.v.l-1 < o.v.l-1;omega)]
  change multiple (o.orders.down.divisor o (o.v.l-1-(o.v.l-1))) (forms K
    (o.v.l-1-o.orders.down.deg (o.v.l-1-(o.v.l-1)))) = _
  rw [Nat.sub_self,e,Diagram.insertRow]
  congr 1
  simp only [Orders.divisor,Orders.down,orders,Diagram.G,Diagram.D,Nat.sub_zero,pow_succ]
  ring

end Cluster

end
end EPI.Quartet
