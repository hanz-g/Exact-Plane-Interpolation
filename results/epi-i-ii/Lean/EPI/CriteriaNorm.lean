import EPI.CriteriaTotals

/-! Integer comparison of the two norm witnesses. Apply Cauchy–Schwarz
only after combining the clipped blocks, so no real square roots are needed. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

theorem triangle {D : Type*} [Fintype D] (x y : D → ℕ) {r t : ℕ}
    (a : normSq x ≤ r^2) (b : normSq y ≤ t^2) :
    normSq (x+y) ≤ (r+t)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have d : (∑ i, x i * y i) ≤ r*t := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow]
    exact h.trans (Nat.mul_le_mul a b)
  have e : normSq (x+y) = normSq x + normSq y + 2 * (∑ i, x i * y i) := by
    simp only [normSq,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e,show (r+t)^2 = r^2 + t^2 + 2 * (r*t) by ring]
  omega

open EPI.Collision
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I]
  (n : J → ℕ) (q : I → Cluster K)
  (X Y : Finset (Odd q)) (S T : Finset (Even q))

def Numerical (p : ℕ) :=
  (2*(∑ i, near (q i).orders) + total n + p + 4*Fintype.card (Odd q))^2 ≤
    normSq (totalWeight n q)

variable (g : Heights q) (h : Disjoint X Y) {r t p : ℕ} (v : Numerical n q p)
  (a : normSq (vector n (minus q X S)) ≤ r^2)
  (b : normSq (vector n (plus q Y T)) ≤ t^2)
include g h v a b

theorem projection_bound :
    2*(2*(∑ i, near (q i).orders) + total n + p + 4*Fintype.card (Odd q)) ≤ r+t := by
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul_left 4 v).trans ((combined n q X Y S T g h).trans (triangle _ _ a b))

theorem summed_bound :
    4*jetLength (totalWeight n q) + 2*p ≤
      normSq (vector n (minus q X S)) + normSq (vector n (plus q Y T)) +
      4*(fee q S + fee q T + inserted q Y + spare (capacity q) X Y) + r + t := by
  have c := projection_bound n q X Y S T g h v a b
  have d := budget n q X Y S T g h
  omega

end
end EPI.Quartet.Criteria
