import EPI.SeamAffineExponent

/-! Entire affine flat models on both faces over each of the three plane charts and twenty direction charts for both curves. -/
namespace EPI.Incidence.Coble.SeamAffine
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
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open MvPolynomial Image
variable {z w : Fin 2 → K} {F G P Q D : Bin K} {S T : Expansion K m}
variable {α : Type*} [Fintype α] {u : α → Fin 2 → K}

variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {p : K × K} {i : Fin 2} {j : Patch}

variable {E E' : Expansion K 1} {F₀ F₁ : Expansion K 11}
variable {W : Fin 2 → PowerSeries K} {β : Plane K}
variable {P₀ : Fin 2 → Geometric K} {y₀ : Input → PowerSeries K}
variable {W₀ : Ten → Fin 2 → PowerSeries K}

structure Two (F : Expansion K 11) (E : Expansion K 1) : Prop where
  same : E.base = F.base
  fast : Entire F
  slow : Entire E

variable [CharZero K] [IsAlgClosed K]

theorem on_plane (V : Cover Y s) (j : Patch) :
    Two (swift V j) (gentle V j) := by
  obtain ⟨z,k⟩ := off_sample e j
  obtain ⟨b,l,r⟩ := regular_at V j k
  refine ⟨b,entire l ?_,entire r ?_⟩
  · exact fun _ g => plane_unit (e:=e) (j:=j) g fun _ h => (regular_at V j h).2.1
  exact fun _ g => plane_unit (e:=e) (j:=j) g fun _ h => (regular_at V j h).2.2

theorem directional (r : PowerSeries.constantCoeff ∘ W = markCoordinate p)
    (t : RadialPair F₀ F₁ E E' W i m n β)
    (a : ∀ z, ¬ OnMark (point e) (vector z .front) → Both F₀ E z)
    (b : ∀ z, z 0 = 0 → Both F₁ E' z) : Two F₁ E' := by
  obtain ⟨u,k,l⟩ := b 0 rfl
  refine ⟨u,entire k ?_,entire l ?_⟩
  · exact fun _ g => radial_unit (e:=e) r t.fast (fun _ h => (a _ h).2.1)
      (fun _ h => (b _ h).2.1) g
  exact fun _ g => radial_unit (e:=e) r t.slow (fun _ h => (a _ h).2.2)
    (fun _ h => (b _ h).2.2) g

structure GlobalCharts (V : Cover Y s) : Prop where
  plane : ∀ j, Two (swift V j) (gentle V j)
  first : ∀ i, Two (Y.first i) (V.slow.first i)
  old : ∀ r i, Two (Y.old r i) (V.slow.old r i)

theorem all_charts (l : MarkChanges V W₀) : GlobalCharts V := by
  refine ⟨on_plane V,fun i => ?_,fun r i => ?_⟩
  · obtain ⟨_,w,_⟩ := l.first i
    exact directional (e:=e) (l.marks 0).1 w (fun _ => regular_at V .front)
      (fun _ => V.first i)
  obtain ⟨_,w,_⟩ := l.old r i
  exact directional (e:=e) (l.marks (FastCurve.indexOf r)).1 w (fun _ => regular_at V .front)
    (fun _ => V.old r i)
end
end EPI.Incidence.Coble.SeamAffine
