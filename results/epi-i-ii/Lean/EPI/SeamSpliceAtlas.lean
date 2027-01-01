import EPI.SeamSpliceSequence

/-! The closed-fiber fiber products on all actual plane and direction charts of the same pair. -/
namespace EPI.Incidence.Coble.Splice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

variable {I J : Ideal A}
variable {F G D : Bin K} {S T : Expansion K m} {z : Fin 2 → K}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {P₀ : Fin 2 → Geometric K} {y₀ : Input → PowerSeries K}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
variable {E E' : Expansion K 1} {F₀ F₁ : Expansion K 11}
variable {W : Fin 2 → PowerSeries K} {β : Plane K}
variable {i : Fin 2} {p : K × K}

structure Pair (F : Expansion K 11) (E : Expansion K 1) : Prop where
  same : E.base = F.base
  fast : Separate F
  slow : Separate E

theorem Pair.data (p : Pair F₀ E) : Nonempty (Data F₀ × Data E) := by
  obtain ⟨a⟩ := p.fast.data
  obtain ⟨b⟩ := p.slow.data
  exact ⟨a,b⟩

structure Atlas (V : Cover Y s) : Prop where
  plane : ∀ j, Pair (swift V j) (gentle V j)
  first : ∀ i, Pair (Y.first i) (V.slow.first i)
  old : ∀ r i, Pair (Y.old r i) (V.slow.old r i)

theorem Atlas.chart (a : Atlas V) : GlobalCharts V :=
  ⟨fun j => ⟨(a.plane j).same,(a.plane j).fast.toEntire,(a.plane j).slow.toEntire⟩,
   fun i => ⟨(a.first i).same,(a.first i).fast.toEntire,(a.first i).slow.toEntire⟩,
   fun r i => ⟨(a.old r i).same,(a.old r i).fast.toEntire,(a.old r i).slow.toEntire⟩⟩

variable [CharZero K] [IsAlgClosed K]

theorem planar (V : Cover Y s) (j : Patch) : Pair (swift V j) (gentle V j) :=
  ⟨(on_plane V j).same,separate_plane (e:=e) (j:=j) fun _ h => (regular_at V j h).2.1,
   separate_plane (e:=e) (j:=j) fun _ h => (regular_at V j h).2.2⟩

theorem directions (r : PowerSeries.constantCoeff ∘ W = markCoordinate p)
    (t : RadialPair F₀ F₁ E E' W i m n β)
    (a : ∀ z, ¬ OnMark (point e) (vector z .front) → Both F₀ E z)
    (b : ∀ z, z 0 = 0 → Both F₁ E' z) : Pair F₁ E' :=
  ⟨(b 0 rfl).1,separate_direction (e:=e) r t.fast (fun _ h => (a _ h).2.1)
    (fun _ h => (b _ h).2.1),separate_direction (e:=e) r t.slow
    (fun _ h => (a _ h).2.2) (fun _ h => (b _ h).2.2)⟩

theorem splice (l : MarkChanges V W₀) : Atlas V := by
  refine ⟨planar V,fun i => ?_,fun r i => ?_⟩
  · obtain ⟨_,w,_⟩ := l.first i
    exact directions (e:=e) (l.marks 0).1 w (fun _ => regular_at V .front)
      (fun _ => V.first i)
  obtain ⟨_,w,_⟩ := l.old r i
  exact directions (e:=e) (l.marks (FastCurve.indexOf r)).1 w (fun _ => regular_at V .front)
    (fun _ => V.old r i)
end
end EPI.Incidence.Coble.Splice
