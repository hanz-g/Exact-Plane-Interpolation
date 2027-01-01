import EPI.FastContactsOverlap

/-! Actual seam contacts modulo the overlap equivalence are in bijection with the original twenty-two labels. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

variable {M : Frame K} {ν : Fin 2 → K}

variable {α β γ : Label} {S : Expansion K 11}

variable {T : Family e v q} {P Q : Location K}
variable {i' : Fin 2}

variable [CharZero K]

def Places (T : Family e v q) := {P : Location K // Meets T P}

def read (P : Places T) : Label := ((classifier T P.val).mp P.property).exists.choose

theorem read_spec (P : Places T) : Reads e (read P) P.val :=
  ((classifier T P.val).mp P.property).exists.choose_spec

theorem read_surjective (T : Family e v q) : Function.Surjective (read (T:=T)) := by
  intro α
  obtain ⟨P,l⟩ := all_labels e α
  exact ⟨⟨P,l.meets T⟩,(read_spec _).unique l⟩

theorem same_iff (P Q : Places T) : Same P.val Q.val ↔ read P = read Q := by
  refine ⟨fun h => ((read_spec P).transfer h Q.property.1).unique (read_spec Q),fun h => ?_⟩
  have k := read_spec P
  rw [h] at k
  exact k.same (read_spec Q)

def overlaps (T : Family e v q) : Setoid (Places T) where
  r P Q := Same P.val Q.val
  iseqv := ⟨fun P => (same_iff P P).mpr rfl,fun {P Q} b =>
    (same_iff Q P).mpr ((same_iff P Q).mp b).symm,fun {P Q R} h k =>
      (same_iff P R).mpr (((same_iff P Q).mp h).trans ((same_iff Q R).mp k))⟩

def toLabel (T : Family e v q) : Quotient (overlaps T) → Label :=
  Quotient.lift read (fun _ _ h => (same_iff _ _).mp h)

theorem no_duplicates (T : Family e v q) : Function.Bijective (toLabel T) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun P Q h => ?_
    exact Quotient.sound ((same_iff P Q).mpr h)
  intro j
  obtain ⟨P,b⟩ := read_surjective T j
  exact ⟨Quotient.mk _ P,b⟩

def labels (T : Family e v q) : Quotient (overlaps T) ≃ Label :=
  Equiv.ofBijective _ (no_duplicates T)

theorem contact_count (T : Family e v q) : Nat.card (Quotient (overlaps T)) = 22 := by
  rw [Nat.card_congr (labels T),Nat.card_eq_fintype_card,Fintype.card_fin]

theorem edge_coordinates (P : Places T) :
    Attached (point e) (chart T P.val) P.val.xy (labels T (Quotient.mk _ P)) :=
  (read_spec P).attached T

end
end EPI.Incidence.Coble.FastContacts
