import EPI.SeamTransport
import EPI.SeamFiltered

/-! Propagation of the two double zeros to all layers. The translated plane coefficients acquire odd orders 1, 3, ..., 2m+1 on each branch. -/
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

def Orders (x : Point K) (f : R K) (W : Fin (m+1) → R K) : Prop :=
  ∀ i, Along (1+2*i.val) (atNode x (translated f W i))

def Contact (v : Fin (m+1) → Rat K) := ∀ i, Along (1+2*i.val) (v i)

theorem contact_iff (t : ∀ i, Planar x i.val (W i) (R' i)) (f : R K) :
    Contact (profile x f R') ↔ Orders x f W := by
  rw [profile_planar t]
  rfl

theorem filtration_of_frame [CharZero K] (o : Marked.Open x) (c : Along 1 (common x))
    (l : generated (axis K) (conic K) m (polynomial R'))
    (u : Aligned x f) : Filtration 1 (polynomial (profile x f R')) := by
  obtain ⟨p,h,y⟩ := l
  rw [profile_eq x y]
  have v : Filtration 0 (firstInput x f) :=
    (Filtration.left (Along.regular _)).add (Filtration.right (u.first o))
  have b : Filtration 0 (secondInput x f) :=
    (Filtration.left (Along.regular _)).add (Filtration.right (u.second o))
  have a := (Filtration.const c).mul (v.plug b p)
  rw [add_zero] at a
  exact a

theorem contact_of_frame [CharZero K] (o : Marked.Open x) (c : Along 1 (common x))
    (l : generated (axis K) (conic K) m (polynomial R'))
    (u : Aligned x f) : Contact (profile x f R') := by
  intro i
  have a := filtration_of_frame o c l u (exponent i)
  rw [coeff_poly,show exponent i 1 = i.val by simp [exponent,EPI.PolynomialJet.index]] at a
  exact a

theorem orders_of_frame [CharZero K] (e : FieldOfDefinition →+* K)
    (t : ∀ i, Planar (point e) i.val (W i) (R' i))
    (l : generated (axis K) (conic K) m (polynomial R'))
    (u : Aligned (point e) f) : Orders (point e) f W :=
  (contact_iff t f).mp (contact_of_frame (opens e) (common_order e) l u)

theorem Contact.evaluate {v : Fin (m+1) → Rat K} (h : Contact v) (l : Along 2 a) (z : Along 0 b) :
    Along (1+2*m) (Bridge.atPair a b (polynomial v)) := by
  rw [eval_poly]
  apply Along.sum
  intro i _
  have r := (h i).mul (l.pow i.rev.val)
  rw [show 1+2*i.val+2*i.rev.val = 1+2*m by have := rev_total i;omega] at r
  exact r.times (by simpa only [zero_mul] using z.pow i.val)

end
end EPI.Incidence.Coble.Seam
