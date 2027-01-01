import EPI.SeamSplitPunctured

/-! The only points removed on a plane chart are the original marked sites. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

variable {D' : Expansion K 11} {E' : Expansion K 1} {z' ν' : Fin 2 → K} {x' y' a b : K}

variable {N : Frame K} {j : Fin 11}

open MvPolynomial

open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ValuedArc Image FastCurve
variable {w : Fin 2 → PowerSeries K} {p : K × K} {i : Fin 2} {m n : ℕ} {g : Plane K}

open SeamAffine
variable {bad : (Fin 2 → K) → Prop} {F G : Bin K}

variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]

def excluded (e : FieldOfDefinition →+* K) (j : Patch) (z : Fin 2 → K) :=
  OnMark (point e) (vector z j)

def omitted (e : FieldOfDefinition →+* K) (p : K × K) (i : Fin 2) (z : Fin 2 → K) :=
  z 0 ≠ 0 ∧ excluded e .front (source p i z)

theorem plane_basis (a : LabelFrame.Atlas V) (j : Patch) :
    Basis e (swift V j) (gentle V j) (excluded e j) := by
  refine ⟨PlaneOverlap.base_ne V j,⟨fun k => slot j (site (point e) k),fun _ h =>
    marked_slot h⟩,fun _ h => ?_,fun z h k => ?_⟩
  · exact (SeamFlat.regular_at V j h).2.1.base
  obtain ⟨v,_,_,l⟩ := a.ordinary j z h k
  exact ⟨v,l⟩
end
end EPI.Incidence.Coble.SplitSections
