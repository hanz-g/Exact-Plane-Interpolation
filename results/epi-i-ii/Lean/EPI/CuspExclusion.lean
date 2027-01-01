import EPI.CuspCoupling

/-! Part I, Lemma 4.2 in the marked plane model with a prescribed slow tangent. The argument excludes even a reducible member of F−K, without using the geometry of a ruled component. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open EPIShared.ActualAtSitesMatrix BiranII
variable [CharZero K] [IsAlgClosed K] {ℓ : R K}

theorem Coupled.rank (t : MarkedPair p (site (point e)) w)
    (u : Coupled p (point e) w s ℓ) : (jetMatrix w (ordersOf partner) 19).rank = 190 := by
  have a := primitive.toNull.adjacent (site (point e))
  rw [plus] at a
  obtain ⟨_,f,h,b⟩ := a
  obtain ⟨g,c,l⟩ := t.sectionLift (old_full e) h
  have z := u.jump t h b c l
  have r := partner_one e
  rw [h0_eq (show 0 ≤ partner.1 by decide),sections,system_dimension] at r
  have k := rank_add_planeDim (ordersOf partner) (site (point e)) 19
  have j := rank_add_planeDim (ordersOf partner) w 19
  change planeDim (ordersOf partner) (site (point e)) 19 = 1 at r
  unfold jetMatrix at z ⊢
  rw [r,show tri 19 = 190 by decide] at k
  rw [show tri 19 = 190 by decide] at j
  omega

theorem Coupled.no_partner (t : MarkedPair p (site (point e)) w)
    (u : Coupled p (point e) w s ℓ) : ¬Effective w partner := by
  intro h
  have a := (effective_iff.mp h).2
  change 0 < planeDim (ordersOf partner) w 19 at a
  have b := rank_add_planeDim (ordersOf partner) w 19
  have z := u.rank t
  unfold jetMatrix at z
  rw [z,show tri 19 = 190 by decide] at b
  omega

variable [IsAlgClosed L] {q : ℕ}

theorem Coupled.exclude (t : MarkedPair p (site (point e)) w) (j : StrictBound w)
    (u : Coupled p (point e) w s ℓ) (c : Component w a) (h : projection a = q • ray) :
    Kdot a ≤ 0 := by
  by_contra! k
  obtain ⟨_,_,d,_⟩ := primitive.null_prime t j c k h
  have z := c.effective
  rw [d,minus] at z
  exact u.no_partner t z

theorem joint_exclude {b : Div} {z : R L} (t : MarkedPair p (site (point e)) w)
    (u : Coupled p (point e) w s ℓ) (x : Actual w b z) (y : Actual w slow s)
    (f : Prime z) (r : Prime s) (k : 0 < Kdot b) (d : b ≠ slow)
    (c : Component w a) (h : projection a = q • ray) : Kdot a ≤ 0 :=
  u.exclude t (joint_strict ((sample_bound e).transfer t.dim)
    (t.inj (sites_injective e)) x y f r k (by simp [k_formula,slow,systemClass,
      Fin.sum_univ_succ]) d) c h

end
end EPI.Incidence.Coble.Cusp
