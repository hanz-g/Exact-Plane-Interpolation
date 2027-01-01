import EPI.EndpointFinite

/-! The physical jet length, sum of orders and squared norm of one
four-point block. All comparisons use the clipped nonnegative orders. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

def near (w : Orders) := w.p + w.q + w.r
def mass (w : Orders) := w.l + near w
def energy (w : Orders) := w.l^2 + w.p^2 + w.q^2 + w.r^2
def charges (w : Orders) := tri w.l + tri w.p + tri w.q + tri w.r

def combine (w x : Orders) : Orders := ⟨w.l+x.l,w.p+x.p,w.q+x.q,w.r+x.r⟩

def tuple (w : Orders) : Fin 4 → ℕ := ![w.l,w.p,w.q,w.r]

theorem double (w : Orders) : 2 * charges w = energy w + mass w := by
  simp only [charges,energy,mass,near,Nat.mul_add,tri_double]
  ring

theorem tri_drop (n : ℕ) : tri (n-1) + n = tri n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.succ_sub_one,tri_step]
    omega

theorem up_sum (w : Orders) : mass w.up ≤ mass w+1 := by
  simp only [mass,near,Orders.up]
  omega

theorem down_sum (w : Orders) (h : 1 ≤ w.l) : mass w.down = mass w+2 := by
  simp only [mass,near,Orders.down]
  omega

variable {K : Type*} [Field K] (o : Cluster K)

theorem stored : charges o.orders + o.v.core.defect = jetLength o.v.w :=
  o.v.total_length.symm

theorem central : o.orders.l = o.v.core.h + near o.orders := by
  simp only [near,Cluster.orders,Diagram.l]
  omega

theorem up_length : charges o.orders.up = charges o.orders + o.v.core.h + 1 := by
  have a := central o
  unfold near at a
  simp only [charges,Orders.up,tri_step]
  have b := tri_drop o.orders.p
  have c := tri_drop o.orders.q
  have d := tri_drop o.orders.r
  omega

theorem down_length (h : 4 ≤ o.v.core.h) :
    charges o.orders.down + (o.v.core.h-3) = charges o.orders := by
  have a := central o
  unfold near at a
  simp only [charges,Orders.down,tri_step]
  have b := tri_drop o.orders.l
  omega

end
end EPI.Quartet.Criteria
