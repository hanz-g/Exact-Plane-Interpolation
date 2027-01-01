import EPI.FastContactsFamily

/-! The actual contact equations yield a unique original label on each chart, and every label occurs on these charts. -/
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

theorem Reads.unique [CharZero K] (h : Reads e α P) (k : Reads e β P) : α = β := by
  cases P with
  | plane z =>
    obtain ⟨i,rfl,r⟩ := h
    obtain ⟨j,rfl,s⟩ := k
    rw [separate_line (opens e) (r.symm.trans s)]
  | above r i z =>
    obtain ⟨b,rfl,t⟩ := h
    obtain ⟨c,rfl,u⟩ := k
    rw [represented_unique (old_separated e r) t u]

theorem Reads.attached (T : Family e v q) (h : Reads e α P) :
    Attached (point e) (chart T P) P.xy α := by
  cases P with
  | plane z =>
    obtain ⟨k,rfl,rfl⟩ := h
    exact T.at_line.points k
  | above r i z =>
    obtain ⟨b,rfl,t⟩ := h
    exact (T.at_old r i).points b z t

theorem Reads.meets (T : Family e v q) (h : Reads e α P) : Meets T P := by
  refine ⟨?_,(h.attached T).1⟩
  cases P with
  | plane => trivial
  | above r i z =>
    obtain ⟨_,_,t⟩ := h
    exact t.1

theorem classifier [CharZero K] (T : Family e v q) (P : Location K) :
    Meets T P ↔ ∃! α, Reads e α P := by
  refine ⟨fun m => ?_,fun u => u.exists.choose_spec.meets T⟩
  suffices h : ∃ α, Reads e α P by
    obtain ⟨α,p⟩ := h
    exact ⟨α,p,fun _ t => t.unique p⟩
  cases P with
  | plane z =>
    obtain ⟨k,t⟩ := (T.at_line.exhaustive z).mp m.2
    exact ⟨_,k,rfl,t⟩
  | above r i z =>
    obtain ⟨b,t,_⟩ := ((T.at_old r i).exhaustive z).mp m
    exact ⟨_,b,rfl,t⟩

theorem all_labels [CharZero K] (e : FieldOfDefinition →+* K) (α : Label) :
    ∃ P, Reads e α P := by
  obtain ⟨⟨⟨_|r,b⟩⟩|k,h⟩ := original_bijective.2 (.inr α)
  · contradiction
  · obtain ⟨i,z,t⟩ := old_covers e r b
    exact ⟨.above r i z,b,(Sum.inr.inj h).symm,t⟩
  · exact ⟨.plane (lineSpot (point e) k),k,(Sum.inr.inj h).symm,rfl⟩

end
end EPI.Incidence.Coble.FastContacts
