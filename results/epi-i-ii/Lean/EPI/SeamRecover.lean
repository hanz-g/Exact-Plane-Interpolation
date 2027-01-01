import EPI.SeamOrders

/-! Conversely, probe the translated binary form in all directions of the prescribed weights. This recovers the full divisibility test over the polynomial ring. -/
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

def back (x : Point K) (b : Bin K) : Rat K := (ratio x)⁻¹ * inc b
def testX (x : Point K) (f a b : Bin K) : Rat K :=
  inc (axis K) ^ 2 * inc (conic K * a) -
    (inc (axis K) * ratio x + inc (conic K) * atNode x f) * back x b

def testY (x : Point K) (b : Bin K) : Rat K := inc (conic K) * back x b

theorem back_regular (e : FieldOfDefinition →+* K) (b : Bin K) :
    Along 0 (back (point e) b) := (ratio_inverse e).times (Along.regular b)

theorem testX_order [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Aligned (point e) f) (a b : Bin K) :
    Along 2 (testX (point e) f a b) :=
  ((Along.axis 2).times (Along.regular _)).sub ((u.second (opens e)).times (back_regular e b))

theorem testY_order (e : FieldOfDefinition →+* K) (b : Bin K) :
    Along 0 (testY (point e) b) := (Along.regular _).times (back_regular e b)

theorem test_pair (x : Point K) (R' : Fin (m+1) → R K) (f a b : Bin K) :
    Bridge.atPair (testX x f a b) (testY x b) (polynomial (profile x f R')) =
    common x * inc (Bridge.atPair (axis K * (axis K * conic K * a - b))
      (conic K * b) (polynomial R')) := by
  have z : ratio x * back x b = inc b := by
    rw [back,← mul_assoc,mul_inv_cancel₀ (ratio_ne x),one_mul]
  rw [profile_value,map_pair,map_mul,map_sub,map_mul,map_mul,map_mul]
  have l : testX x f a b + atNode x f * testY x b =
      inc (axis K) * (inc (axis K)*inc (conic K)*inc a - inc b) := by
    rw [testX,testY,map_mul]
    linear_combination -inc (axis K) * z
  rw [l,testY,mul_left_comm (ratio x),z]

theorem Contact.recover [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Aligned (point e) f) (h : Contact (profile (point e) f R')) :
    weighted (axis K) (conic K) m (polynomial R') := by
  intro a b
  have z := h.evaluate (testX_order e u a b) (testY_order e b)
  rw [test_pair] at z
  exact along_inc.mp (cancel_common _ z)

theorem Orders.recover [CharZero K] (e : FieldOfDefinition →+* K)
    (t : ∀ i, Planar (point e) i.val (W i) (R' i))
    (u : Aligned (point e) f) (h : Orders (point e) f W) :
    weighted (axis K) (conic K) m (polynomial R') :=
  Contact.recover e u ((contact_iff t f).mpr h)

end
end EPI.Incidence.Coble.Seam
