import EPI.SlowContactsAtlas

/-! All simultaneous zeros of the two special equations are transverse. There are no unaccounted singular seam points. -/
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
def Hit (L₀ : Expansion K 1) (z : Fin 2 → K) :=
  eval z (central L₀) = 0 ∧ eval z (layers L₀ 0) = 0

theorem Matches.avoids (a : Matches S 1 q₁ L₀) (z : Fin 2 → K) : ¬ Hit L₀ z := by
  intro h
  have y := h.2
  rw [layers,Function.comp_apply,a.leading,map_one] at y
  exact one_ne_zero y

theorem Atlas.first_contact [CharZero K] [IsAlgClosed K] (D : Atlas T s) (i : Fin 2)
    (z : Fin 2 → K) :
    AtContact PowerSeries.constantCoeff z (D.first i).base (D.first i).layer ↔
      ∃! b, Represents (endVector (point e) b) i z := by
  change NodeLocal.Contact z (central (D.first i)) _ ↔ _
  rw [D.origin,(D.first_eq i).leading,both_ends D.equation]

theorem Atlas.transverse [CharZero K] [IsAlgClosed K] (D : Atlas T s)
    (d : Hit (D.first i) z) :
    AtContact PowerSeries.constantCoeff z (D.first i).base (D.first i).layer := by
  obtain ⟨h,b⟩ := d
  rw [D.origin] at h
  rw [layers,Function.comp_apply,(D.first_eq i).leading,eval_X] at b
  have t := Seam.node e D.equation
  rw [first_cone t b] at h
  have k : ∃ b', Represents (endVector (point e) b') i z := by
    rcases at_origin_directions t (ray_ne _ _) h with p | p
    · exact ⟨false,b,p⟩
    exact ⟨true,b,p⟩
  obtain ⟨β,w⟩ := k
  exact (D.first_contact i z).mpr ⟨β,w,fun _ r => represented_unique (separated (opens e)) r w⟩

theorem Atlas.coefficient [CharZero K] [IsAlgClosed K] (D : Atlas T s)
    (d : Hit (D.first i) z) : eval z (layers (D.first i) 1) ≠ 0 := by
  obtain ⟨b,p,_⟩ := (D.first_contact i z).mp (D.transverse d)
  exact D.unit i b z p

end
end EPI.Incidence.Coble.SlowContacts
