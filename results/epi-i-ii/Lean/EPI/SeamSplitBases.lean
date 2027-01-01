import EPI.SeamSplitRay

/-! Reduced center equations and located points on all 23 bases of the given family. -/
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

structure Bases (V : Cover Y s) : Prop where
  plane : ∀ j, Basis e (swift V j) (gentle V j) (excluded e j)
  first : ∀ i, Basis e (Y.first i) (V.slow.first i) (omitted e (site (point e) 0) i)
  old : ∀ r i, Basis e (Y.old r i) (V.slow.old r i)
    (omitted e (site (point e) (indexOf r)) i)

theorem bases (a : LabelFrame.Atlas V) (m : MarkChanges V W₀) : Bases V := by
  refine ⟨plane_basis a,fun i => ?_,fun r i => ?_⟩
  · obtain ⟨b,g,_⟩ := m.first i
    apply ray_basis (plane_basis a .front) g (m.marks 0).1 (fun _ h => V.first i h)
    intro z h k
    obtain ⟨_,_,l⟩ := a.moving i z h k
    exact ⟨_,l⟩
  obtain ⟨b,g,_⟩ := m.old r i
  apply ray_basis (plane_basis a .front) g (m.marks (indexOf r)).1 (fun _ h => V.old r i h)
  intro z h k
  obtain ⟨_,_,l⟩ := a.older r i z h k
  exact ⟨_,l⟩
end
end EPI.Incidence.Coble.SplitSections
