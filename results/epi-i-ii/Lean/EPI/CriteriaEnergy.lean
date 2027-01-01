import EPI.CriteriaPay

/-! Exact integral identities for the Hadamard vector. The sum of one
unchanged and one lowered odd block already equals the doubled exact vector. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

def original (v : Diagram) := v.x^2+v.y^2+v.z^2+v.t^2

theorem before (v : Diagram) :
    2 * jetLength v.w = original v + v.x + v.y + v.z + v.t := by
  rw [Diagram.w,weight_length]
  simp only [Nat.mul_add,tri_double,original]
  ring

theorem energy_same (w : Orders) :
    energy (combine w w) = 4*energy w := by
  simp only [energy,combine]
  ring

theorem drop_sq (u : ℕ) (h : 1 ≤ u) :
    (u+(u-1))^2 + 4*u = 4*u^2 + 1 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

variable {K : Type*} [Field K] (o : Cluster K)

theorem base_energy (e : o.v.core.even = true) : original o.v = energy o.orders := by
  have a := before o.v
  have b := double o.orders
  have p := o.v.parity
  have z := stored o
  rw [Core.defect,ite_eq_left e] at z
  rw [ite_eq_left e] at p
  have t : mass o.orders = o.v.l + (o.v.p+o.v.q+o.v.r) := rfl
  have l : o.v.l = 2*o.v.core.b + (o.v.p+o.v.q+o.v.r) := by
    have u := central o
    change o.v.l = o.v.core.h + (o.v.p+o.v.q+o.v.r) at u
    rwa [height_even o e] at u
  omega

theorem odd_energy (e : o.v.core.even = false) :
    original o.v + o.v.core.h = energy o.orders + 1 := by
  have a := before o.v
  have b := double o.orders
  have p := o.v.parity
  have z := stored o
  rw [Core.defect,e,ite_eq_right (by decide)] at z
  rw [e,ite_eq_right (by decide)] at p
  have t : mass o.orders = o.v.l + near o.orders := rfl
  have h : o.v.l = o.v.core.h + near o.orders := central o
  omega

theorem cancel_odd (e : o.v.core.even = false) (h : 4 ≤ o.v.core.h) :
    4*original o.v = energy (combine o.orders o.orders.down) := by
  have a := odd_energy o e
  have x := central o
  have y := drop_sq o.orders.l (by omega)
  simp only [near] at x
  simp only [energy,combine,Orders.down] at a ⊢
  nlinarith

end
end EPI.Quartet.Criteria
