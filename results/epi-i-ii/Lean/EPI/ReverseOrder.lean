import EPI.ReverseSubstitution

/-! The reverse correspondence preserves the old orders and recovers
the full leading polynomial from the finite list of matching tests. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H P Q t L W : ℕ} {a Φ : Contact → K} {U : ℤ}

theorem J_degree (A B D : Contact → K) (w : Col H P → K) (e : Contact) :
    (J A B D w e).natDegree ≤ H := by
  apply natDegree_sum_le_of_forall_le
  intro b _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp,binary]
  have e₁ : ((1 : K[X])-X).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (by simp)
  have e₂ : ((1 : K[X])+X).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (by simp)
  have d : ((1-X)^b.1.val * (1+(X : K[X]))^(H-b.1.val)).natDegree ≤ H := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_pow]
    have u := Nat.mul_le_mul_left b.1.val e₁
    have v := Nat.mul_le_mul_left (H-b.1.val) e₂
    omega
  exact (Nat.mul_le_mul d ((natDegree_C_mul_le ..).trans_eq natDegree_X)).trans_eq
    (Nat.mul_one _)

theorem old_order [CharZero K] (reg : Regular a) (v : Col H Q → K) (w : Col H P → K)
    (he : backward a v = zMap K (delta a ^ t) * encode w) : OldOrder a v t := by
  intro e
  rw [contact_iff]
  have g := delta_initial a e
  have hn : (C (tangent a e * den a e) : K[X]) ≠ 0 :=
    C_ne_zero.mpr (mul_ne_zero (reg.tangent_ne e) (reg.den_ne e))
  apply ((g.pow 2).pow H).cancel_order (pow_ne_zero _ (pow_ne_zero _ hn))
  have hr := congrArg (arc (a e)) (inverse a v w _ he)
  simp only [map_mul,arc_lift,map_pow] at hr
  rw [← hr,one_mul,add_comm,pow_add]
  have h : X^t ∣ atBase (a e) (delta a) ^ t := by simpa using (g.pow t).dvd
  exact mul_dvd_mul h (forward_initial reg w e).dvd

theorem cutoff {p q : K[X]} (dp : p.natDegree ≤ L) (dq : q.natDegree ≤ L)
    (eq : ∀ k, k ≤ L → p.coeff k = q.coeff k) : p = q := by
  ext k
  by_cases h : k ≤ L
  · exact eq _ h
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k),
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k)]

theorem old_compared [CharZero K] (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (v : Col H Q → K) (w : Col H P → K)
    (he : backward a v = zMap K (delta a ^ t) * encode w)
    (hu : U = (↑(2*H) : ℤ)-t) (hl : min H (t/2) ≤ L)
    (hm : Matched a (prefactor a Φ U W) (scale a) w L) :
    Compared a Φ v t W := by
  have h := old_order reg v w he
  have q (e : Contact) := normalized_J reg e (hp e) v w (h e) he U hu W
  have d (e : Contact) : (normalized a Φ v t W e).natDegree ≤ L := by
    apply le_trans _ hl
    refine le_min ?_ (normalized_degree _ _ _ _ _ _)
    rw [q]
    exact J_degree _ _ _ _ _
  intro g i
  apply cutoff (d _) (d _)
  intro k hk
  rw [q,q]
  exact hm g i k hk

end
end EPI.Roster.Transform
