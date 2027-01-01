import EPI.CriteriaSizes

/-! Local length and defect inequalities of Part II §10. The sum of
orders cancels when twice the jet length is replaced by the squared norm. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] (o : Cluster K)

theorem mass_split : mass o.orders = o.v.core.h + 2*near o.orders := by
  rw [mass,central]
  omega

theorem height_even (e : o.v.core.even = true) : o.v.core.h = 2 * o.v.core.b := by
  cases h : o.v.core <;> simp [h,Core.h,Core.even,Core.b] at e ⊢

theorem height_odd (h : 4 ≤ o.v.core.h) : o.v.core.h ≤ 2*(o.v.core.b-1)+3 := by
  have a := o.v.core.half
  omega

theorem even_charge (e : o.v.core.even = true) (r : Prop) [Decidable r] :
    let w := if r then o.orders.up else o.orders
    let a := if r then 0 else o.v.core.b
    jetLength o.v.w ≤ charges w + a ∧
      2*jetLength o.v.w ≤ energy w + 4*a + 2*near o.orders := by
  have z := stored o
  rw [Core.defect,ite_eq_left e] at z
  have x := double o.orders
  have t := mass_split o
  have b := height_even o e
  dsimp only
  split
  · have d := double o.orders.up
    have l := up_length o
    have u := up_sum o.orders
    omega
  · omega

theorem odd_charge (e : o.v.core.even = false) (h : 4 ≤ o.v.core.h)
    (r s : Prop) [Decidable r] [Decidable s] (a : ¬(r ∧ s)) :
    let w := if r then o.orders.up else o.orders
    let y := if s then o.orders.down else o.orders
    let b := if s then o.v.core.h-3 else 0
    let c := if r ∨ s then 0 else o.v.core.b-1
    jetLength o.v.w ≤ charges w ∧ jetLength o.v.w ≤ charges y + b ∧
      4*jetLength o.v.w ≤ energy w + energy y + 4*(b+c+near o.orders) + 8 := by
  have z := stored o
  rw [Core.defect,e,ite_eq_right (by decide)] at z
  have t := mass_split o
  have b := height_odd o h
  have d := double o.orders
  have l := up_length o
  have m := down_length o h
  have u := double o.orders.up
  have v := double o.orders.down
  have f := up_sum o.orders
  have g := down_sum o.orders (by have := central o;omega)
  dsimp only
  split_ifs <;> first | omega | tauto

end
end EPI.Quartet.Criteria
