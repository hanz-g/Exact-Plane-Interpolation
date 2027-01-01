import EPI.AsymptoticNef

/-! The strict real margin pays for the retained directions, all odd penalties and the height cutoff. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {K I J : Type*} [Field K] [Fintype J] [Fintype I] (n : J → ℕ) (q : I → Cluster K)

def allowance (J I : Type*) [Fintype J] [Fintype I] :=
  count J (retain I) + 4 * Fintype.card I

theorem cost_ray (r : ℝ) :
    cost (ray r (vector n (plain q))) = ((2*(∑ i, near (q i).orders)+total n:ℕ) : ℝ)/r := by
  simp only [cost,ray,spread,vector,Sum.elim_inl,Sum.elim_inr,plain,near,total,
    Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  simp [tuple,div_eq_mul_inv,Finset.sum_mul,add_mul,mul_assoc,Finset.sum_add_distrib]

theorem pay {r : ℝ} (e : r = radius (totalWeight n q)) (h : 0 < r)
    (v : cost (ray r (vector n (plain q))) + allowance J I / r < 1) :
    Numerical n q (count J (retain I)) := by
  rw [cost_ray,← add_div,div_lt_iff₀ h,one_mul] at v
  have t : Fintype.card (Odd q) ≤ Fintype.card I :=
    Fintype.card_le_of_injective _ (Subtype.val_injective (p:=_))
  let b := 2*(∑ i, near (q i).orders)+total n
  have y : b + count J (retain I) + 4*Fintype.card (Odd q) ≤ b + allowance J I := by
    unfold allowance
    omega
  have c := pow_le_pow_left₀ (by positivity) v.le 2
  rw [e,radius_sq,← Nat.cast_add] at c
  exact le_trans (Nat.pow_le_pow_left y 2) (by exact_mod_cast c)

omit [Fintype I] [Fintype J] in
theorem heights {r : ℝ} (h : 0 < r)
    (v : ∀ i, 4 / r < excess (ray r (vector n (plain q))) i) : Heights q := by
  intro i _
  have e := v i
  rw [excess_ray,div_lt_div_iff_of_pos_right h] at e
  have x : (4:ℕ) + near (q i).orders ≤ (q i).orders.l := by
    have t := (lt_sub_iff_add_lt.mp e).le
    exact_mod_cast t
  have y := central (q i)
  omega

end
end EPI.Quartet.Asymptotic
