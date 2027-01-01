import EPI.ArcBase

/-! The inverse formula forces all opposite weighted conditions, even
without choosing a local square root. The sign of u need not be fixed. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q P t : ℕ} {a : Contact → K}

theorem homogeneous_dvd {S : Type*} [CommRing S] (v : Col H Q → K)
    (f : K[X] →+* S) {p x y : S} (hx : p ∣ x) (hy : p ∣ y) :
    p^H ∣ homogeneous v f x y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨w,hw⟩ := hy
  rw [hu,hw,homogeneous_scalar]
  exact dvd_mul_right _ _

theorem arc_backward (a : Contact → K) (b : K) (v : Col H Q → K) :
    arc b (backward a v) = homogeneous v (atBase b) (R₀ a b) (R₁ a b) :=
  sub_backward a v _ _

theorem arc_forward (a : Contact → K) (b : K) (v : Col H P → K) :
    arc b (forward a v) = homogeneous v (atBase b) (S₀ a b) (S₁ a b) :=
  sub_forward a v _ _

theorem opposite_order [CharZero K] (reg : Regular a) (e : Contact)
    (v : Col H Q → K) (w : Col H P → K)
    (he : backward a v = zMap K (delta a ^ t) * encode w) :
    AtContact w (-a e) (2*H-t) := by
  rw [contact_iff]
  by_cases h : 2*H ≤ t
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact one_dvd _
  have hn : -C (tangent a e * den a e) ≠ 0 :=
    neg_ne_zero.mpr (C_ne_zero.mpr (mul_ne_zero (reg.tangent_ne e) (reg.den_ne e)))
  apply ((delta_opposite a e).pow t).cancel_order (pow_ne_zero t hn)
  rw [one_mul,show t+(2*H-t) = 2*H by omega,← map_pow,← arc_lift,
    ← map_mul,← he,arc_backward,pow_mul]
  have d := R_opposite a e (reg.den_ne e)
  exact homogeneous_dvd _ _ d.1 d.2

theorem opposite_weighted [CharZero K] (reg : Regular a)
    (v : Col H Q → K) (w : Col H P → K)
    (he : backward a v = zMap K (delta a ^ t) * encode w) :
    Weighted a w (2*H-t) := by
  apply (weighted_iff _ reg.sep _ _).mpr
  intro e r l hl
  have h := opposite_order reg e v w he r
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff] at h
  exact h l hl

end
end EPI.Roster.Transform
