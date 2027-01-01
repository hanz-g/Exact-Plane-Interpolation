import EPI.FastContactsEnds

/-! Two simple cycles of lengths sixteen and six, with the strict line as their only common vertex. Vertices record the chosen original node and bridge numbering. -/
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

def lineV : Vertex := .inl none
def oldV (i : Fin 9) : Vertex := .inl (some i)
def bridgeV (i : Fin 11) : Vertex := .inr i

def longVertices : Fin 16 → Vertex :=
  ![lineV,bridgeV 0,oldV 7,bridgeV 8,oldV 2,bridgeV 4,oldV 0,bridgeV 5,
    oldV 8,bridgeV 9,oldV 3,bridgeV 6,oldV 1,bridgeV 7,oldV 6,bridgeV 3]

def shortVertices : Fin 6 → Vertex :=
  ![lineV,bridgeV 1,oldV 5,bridgeV 10,oldV 4,bridgeV 2]

set_option maxHeartbeats 1400000 in
theorem consecutive :
    (∀ i, joins (longWalk i) (longVertices i) (longVertices (i+1))) ∧
    (∀ i, joins (shortWalk i) (shortVertices i) (shortVertices (i+1))) := by
  unfold joins
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem vertices_simple :
    Function.Injective longVertices ∧ Function.Injective shortVertices ∧
    (∀ i j, longVertices i = shortVertices j ↔ i = 0 ∧ j = 0) := by
  have l : ∀ i j, longVertices i = longVertices j → i = j := by decide +kernel
  have s : ∀ i j, shortVertices i = shortVertices j → i = j := by decide +kernel
  exact ⟨fun _ _ => l _ _,fun _ _ => s _ _,by decide +kernel⟩

set_option maxHeartbeats 1600000 in
theorem all_vertices : ∀ x : Vertex, (∃ i, longVertices i = x) ∨ ∃ i, shortVertices i = x := by
  decide +kernel

theorem ranks : Fintype.card Vertex = 21 ∧ Fintype.card Label + 1 - Fintype.card Vertex = 2 := by
  simp [Vertex,Label]

end
end EPI.Incidence.Coble.FastContacts
