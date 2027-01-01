import EPI.MarkedGermFamily

/-! Direct inverse substitution at the two branches. This eliminates the extra conic factor and its coprimality cancellation in the proof of the plane matching criterion. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}


theorem Contact.inverse [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Aligned (point e) f) (h : Contact (profile (point e) f R')) :
    regular (axis K) (conic K) m (polynomial R') := by
  intro a b
  let x := point e
  let s := inc (axis K)
  let q := inc (conic K)
  let r := ratio x
  let D := atNode x f
  let a' := back x (C a)
  let b' := back x (C b)
  let A := (s*r + q*D)*a' - (s*D)*b'
  let B := s*b' - q*a'
  have la : Along 2 A := ((u.second (opens e)).times (back_regular e _)).sub
    ((u.first (opens e)).times (back_regular e _))
  have lb : Along 0 B := ((Along.regular _).times (back_regular e _)).sub
    ((Along.regular _).times (back_regular e _))
  have z := h.evaluate la lb
  have va : r*a' = inc (C a) := by
    unfold a' back r
    rw [← mul_assoc,mul_inv_cancel₀ (ratio_ne x),one_mul]
  have vb : r*b' = inc (C b) := by
    unfold b' back r
    rw [← mul_assoc,mul_inv_cancel₀ (ratio_ne x),one_mul]
  have d : A + atNode (point e) f * B = inc (axis K * C a) := by
    rw [map_mul,← va]
    change _ + D*B = s*(r*a')
    unfold A B
    ring
  have y : ratio (point e) * B = inc (axis K * C b + -conic K * C a) := by
    rw [map_add,map_mul,map_mul,map_neg,← va,← vb]
    change r*B = s*(r*b') + -q*(r*a')
    unfold B
    ring
  rw [profile_value,d,y,← map_pair] at z
  rw [pair_change]
  exact along_inc.mp (cancel_common _ z)

theorem direct_criterion [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Aligned (point e) f) (t : ∀ i, (R' i).IsHomogeneous (2*m)) :
    Contact (profile (point e) f R') ↔ generated (axis K) (conic K) m (polynomial R') := by
  refine ⟨fun c => ?_,fun l => contact_of_frame (opens e) (common_order e) l u⟩
  have h := polynomial_bidegree t
  refine (inverse_criterion 1 1 (axis_form K) (by rw [axis_value,one_mul]) h.1 ?_).mpr (c.inverse e u)
  intro a b
  rw [pair_change]
  apply h.2
  · rw [mul_comm]
    exact (axis_form K).C_mul _
  rw [mul_comm (axis K),mul_comm (-conic K)]
  exact ((axis_form K).C_mul _).add ((conic_form K).neg.C_mul _)

end
end EPI.Incidence.Coble.Seam
