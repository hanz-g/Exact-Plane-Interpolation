import EPI.SlowContactsHits

/-! The actual slow contacts modulo equality of exceptional directions form a two-element set. -/
namespace EPI.Incidence.Coble.SlowContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

open FastCurve
variable {s : Bin (Geometric K)} {b₀ b₁ : Bool} {i' : Fin 2}

variable {old moved : Ten → L × L} {j' q' s' : Bin L} {c h : L} {Z : Fin 2 → L}

variable {O : Ten → Geometric K × Geometric K} {U : Fin 2 → Geometric K}
variable {J' Q' : Bin (Geometric K)} {c' : Geometric K}

variable {D : Atlas T s}
variable [CharZero K] [IsAlgClosed K]

def Points (D : Atlas T s) := {p : Fin 2 × (Fin 2 → K) // Hit (D.first p.1) p.2}

def endOf (P : Points D) : Bool :=
  ((D.first_contact _ _).mp (D.transverse P.property)).exists.choose

theorem endOf_spec (P : Points D) :
    Represents (endVector (point e) (endOf P)) P.val.1 P.val.2 :=
  ((D.first_contact _ _).mp (D.transverse P.property)).exists.choose_spec

theorem endOf_surjective (D : Atlas T s) : Function.Surjective (endOf (D:=D)) := by
  intro b
  obtain ⟨i,z,h⟩ := endpoint_exists (opens e) b
  have d := (D.first_contact i z).mpr ⟨b,h,fun _ r => represented_unique (separated (opens e)) r h⟩
  let P : Points D := ⟨(i,z),d.on_base,d.on_lead⟩
  exact ⟨P,represented_unique (separated (opens e)) (endOf_spec P) h⟩

def sameRay (P Q : Points D) :=
  Parallel (ray P.val.1 (P.val.2 1)) (ray Q.val.1 (Q.val.2 1))

theorem sameRay_iff (P Q : Points D) : sameRay P Q ↔ endOf P = endOf Q := by
  constructor
  · intro h
    exact represented_unique (separated (opens e))
      ((endOf_spec P).move_chart h (endOf_spec Q).1) (endOf_spec Q)
  intro h
  have t := endOf_spec P
  rw [h] at t
  exact t.overlap (endOf_spec Q)

def identify (D : Atlas T s) : Setoid (Points D) where
  r := sameRay
  iseqv := ⟨fun P => (sameRay_iff P P).mpr rfl,fun {P Q} h =>
    (sameRay_iff Q P).mpr ((sameRay_iff P Q).mp h).symm,fun {P Q R} h t =>
    (sameRay_iff P R).mpr (((sameRay_iff P Q).mp h).trans ((sameRay_iff Q R).mp t))⟩

def branch (D : Atlas T s) : Quotient (identify D) → Bool :=
  Quotient.lift endOf (fun _ _ h => (sameRay_iff _ _).mp h)

theorem branch_bijective (D : Atlas T s) : Function.Bijective (branch D) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun P Q h => ?_
    exact Quotient.sound ((sameRay_iff P Q).mpr h)
  intro b
  obtain ⟨P,h⟩ := endOf_surjective D b
  exact ⟨Quotient.mk _ P,h⟩

def endpoints (D : Atlas T s) : Quotient (identify D) ≃ Bool :=
  Equiv.ofBijective _ (branch_bijective D)

theorem edge_count (D : Atlas T s) : Nat.card (Quotient (identify D)) = 2 := by
  rw [Nat.card_congr (endpoints D),Nat.card_eq_fintype_card,Fintype.card_bool]

theorem edge_disk {ρ : A →+* K} {al : K →+* A} (l : MarkedSlice.Thick ρ al)
    (P : Points D) :
    let W := D.first P.val.1
    ∃ f : Total ρ al P.val.2 W.base W.layer ≃ Parameters ρ, ∀ x,
      (f x).val = totalCoordinates x ∧
      x.val.1 PowerSeries.X = (f x).val.1 * (f x).val.2 :=
  total_disk l (D.transverse P.property)

end
end EPI.Incidence.Coble.SlowContacts
