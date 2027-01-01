import EPI.FastContactsEdges

/-! The two ends of an edge are determined by the original plane or exceptional chart and the actual vanishing linear factor on its ruling. -/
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

abbrev Vertex := Option (Fin 9) ⊕ Fin 11

def oldEnd : Label → Option (Fin 9) :=
  ![none,none,none,none,some 0,some 0,some 1,some 1,some 2,some 3,some 4,some 7,
    some 5,some 4,some 6,some 2,some 8,some 3,some 6,some 7,some 8,some 5]

def bridgeEnd (α : Label) : Fin 11 := ⟨α.val % 11, Nat.mod_lt _ (by decide)⟩

theorem at_anchor (k : Fin 4) : oldEnd (k.castAdd 18) = none := by
  revert k;decide +kernel

theorem at_branch (r : Fin 9) (b : Bool) : oldEnd (Image.label (r,b)) = some r := by
  revert r b;decide +kernel

theorem at_bridge (α : Label) (j : Fin 11) : OnBridge j α ↔ bridgeEnd α = j := by
  unfold OnBridge
  revert α j
  decide +kernel

def component : Location K → Option (Fin 9)
  | .plane _ => none
  | .above r _ _ => some r

theorem Reads.component_eq (l : Reads e α P) : oldEnd α = component P := by
  cases P with
  | plane =>
    obtain ⟨k,rfl,_⟩ := l
    exact at_anchor k
  | above r =>
    obtain ⟨b,rfl,_⟩ := l
    exact at_branch r b

theorem Reads.frame_eq (T : Family e v q) (l : Reads e α P) :
    ∃ M, Ruling (point e) (parameterAt (point e) α)
      (fiberAt P.xy (specialLayers (chart T P))) M ∧
      ∀ j, Hit (point e) M 1 0 j ↔ bridgeEnd α = j := by
  obtain ⟨M,k,h⟩ := (l.attached T).attachments (opens e) (point_solves e)
  exact ⟨M,k,fun j => (h j).trans (at_bridge α j)⟩

def joins (α : Label) (x y : Vertex) : Prop :=
  (x = .inl (oldEnd α) ∧ y = .inr (bridgeEnd α)) ∨
  (y = .inl (oldEnd α) ∧ x = .inr (bridgeEnd α))

end
end EPI.Incidence.Coble.FastContacts
