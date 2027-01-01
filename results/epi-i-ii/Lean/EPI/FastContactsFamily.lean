import EPI.FastContactsComponents

/-! One system of integral expansions on the original twenty blowup charts and the common plane chart of the four remaining contacts. -/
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

structure Family (e : FieldOfDefinition →+* K) (v : Ten → Geometric K × Geometric K)
    (q : Bin (Geometric K)) where
  line : Expansion K 11
  old : Fin 9 → Fin 2 → Expansion K 11
  first : Fin 2 → Expansion K 11
  at_line : LinePiece (point e) q line
  at_old : ∀ r i, OldPiece e r i v q (old r i)
  at_first : ∀ i, FirstPiece (point e) i v q (first i)

structure Centers (T : Family e v q) (F : H 3 K) (u : Fin 2 → K)
    (W G : Levels → Bin K) : Prop where
  plane_base : specialBase T.line = lastPlane K F
  plane_layers : specialLayers T.line = lastLayers W
  old_base : ∀ r i, specialBase (T.old r i) = strict (site (point e) (indexOf r)) i 2 (affine F)
  old_layers : ∀ r i, specialLayers (T.old r i) = oldLayer (site (point e) (indexOf r)) i W
  first_base : ∀ i, specialBase (T.first i) = strict (0,0) i 2 (affine F)
  first_layers : ∀ i, specialLayers (T.first i) = firstLayer i (recentered F u W G)

theorem family [CharZero K] [IsAlgClosed K]
    (l : Equation (point e) F) (s : Seed (point e) W R₀)
    (a : Aligned (point e) (direction u (affine F)))
    (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) :
    ∃ T : Family e (marks (genericMap K) y) (fastForm (genericMap K) y), Centers T F u W G₀ := by
  obtain ⟨d,b,c,l'⟩ := line_piece l s k p
  choose o s₁ s₂ h using old_piece l s k p
  choose f v₁ v₂ g using first_piece l s a k p
  exact ⟨⟨d,o,f,l',h,g⟩,b,c,s₁,s₂,v₁,v₂⟩

inductive Location (K : Type*) where
  | plane (z : Fin 2 → K)
  | above (r : Fin 9) (i : Fin 2) (z : Fin 2 → K)

def chart (T : Family e v q) : Location K → Expansion K 11
  | .plane _ => T.line
  | .above r i _ => T.old r i

def Location.xy : Location K → Fin 2 → K
  | .plane z => z
  | .above _ _ z => z

def Location.accepted : Location K → Prop
  | .plane _ => True
  | .above _ _ z => z 0 = 0

def Meets (T : Family e v q) (p : Location K) :=
  p.accepted ∧ AtContact PowerSeries.constantCoeff p.xy (chart T p).base (chart T p).layer

def Reads (e : FieldOfDefinition →+* K) (α : Label) : Location K → Prop
  | .plane z => ∃ k : Fin 4, α = k.castAdd 18 ∧ z = lineSpot (point e) k
  | .above r i z => ∃ b, α = Image.label (r,b) ∧ Represents (oldVector e r b) i z

end
end EPI.Incidence.Coble.FastContacts
