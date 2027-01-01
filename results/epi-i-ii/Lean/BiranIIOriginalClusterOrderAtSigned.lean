import EPI.DirectionsSelect

/-! The literal signed divisor shift behind the clipped original
orders of the already proved quartet row system. A raised center
may have a signed near weight -1, not zero as a divisor class.
Only the polynomial row order is clipped to zero. -/
namespace BiranII.OriginalClusterOrderAtSigned
open EPI.Quartet EPI.Quartet.Cluster Classical
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {J : Type w}

/-- Exact same signed shifts for every original odd restriction,
odd insertion, and even zero-restriction subset. No rank or
finite certificate is re-evaluated. -/
theorem actual_original_orderAt_signed_clipping
    (o : J → Cluster k) (A B : Finset (Odd o)) (T : Finset (Even o))
    (hAB : Disjoint A B) (j : J) :
    let δ : ℤ := if lowers o B j then -1 else if raises o A T j then 1 else 0
    let w := orderAt o A B T j
    δ = (if raises o A T j then 1 else 0) - (if lowers o B j then 1 else 0) ∧
    0 ≤ ((o j).v.l : ℤ) + δ ∧ Int.toNat (((o j).v.l : ℤ) + δ) = w.l ∧
    -1 ≤ ((o j).v.p : ℤ) - δ ∧ Int.toNat (((o j).v.p : ℤ) - δ) = w.p ∧
    -1 ≤ ((o j).v.q : ℤ) - δ ∧ Int.toNat (((o j).v.q : ℤ) - δ) = w.q ∧
    -1 ≤ ((o j).v.r : ℤ) - δ ∧ Int.toNat (((o j).v.r : ℤ) - δ) = w.r := by
  classical
  intro δ w
  by_cases hL : lowers o B j
  · have hR : ¬ raises o A T j := separate_changes o A B T hAB j hL
    have hPos : 0 < (o j).v.l := by
      obtain ⟨a,ha⟩ := hL
      have hh := a.val.property.2
      change 4 ≤ (o a.val.val).v.core.h at hh
      rw [ha] at hh
      unfold EPI.Quartet.Diagram.l
      omega
    simp only [δ,w,orderAt,ite_eq_left hL,ite_eq_right hR,EPI.Quartet.Cluster.orders,Orders.down]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · by_cases hR : raises o A T j
    · simp only [δ,w,orderAt,ite_eq_right hL,ite_eq_left hR,EPI.Quartet.Cluster.orders,Orders.up]
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
    · simp only [δ,w,orderAt,ite_eq_right hL,ite_eq_right hR,EPI.Quartet.Cluster.orders]
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

end
end BiranII.OriginalClusterOrderAtSigned
