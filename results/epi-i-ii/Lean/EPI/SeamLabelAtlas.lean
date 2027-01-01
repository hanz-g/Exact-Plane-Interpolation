import EPI.SeamLabelAttachments

/-! All geometric rulings are framed over the specified cover of the proper transform of the sextic. -/
namespace EPI.Incidence.Coble.LabelFrame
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.Moments
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

variable {f g₀ : Bin K} {p : K × K} {r i₀ : Fin 2}

open FastCurve
variable {y₀ : Input → PowerSeries K} {P₀ : Fin 2 → Geometric K}
variable {F₀ : H 3 K} {O : Ten → Geometric K × Geometric K}
variable {X₀ : Fin 2 → Geometric K} {u₀ : Fin 2 → K}
variable {q₀ : Bin (Geometric K)} {c : Geometric K}

variable {J₀ : Ten} {r₀ : Fin 9}

variable {π : A →+* K} {α : K →+* A} {φ : PowerSeries K →+* A}

variable {M N : Frame K} {ν : Fin 2 → K}

variable [CharZero K] [IsAlgClosed K]
variable {W₀ : Ten → Fin 2 → PowerSeries K}

structure Atlas (V : Cover Y s) : Prop extends spliceData : Splice.Atlas V where
  ordinary : ∀ i z, ¬ OnMark (point e) (vector z i) →
    eval z (residualBase (swift V i)) = 0 →
    ∃ ν, ν ≠ 0 ∧ Parallel (vector z i) (Image.atPair (point e) ν) ∧
      Located e (swift V i) (gentle V i) z ν
  older : ∀ r i (z : Fin 2 → K), z 0 = 0 → eval z (residualBase (Y.old r i)) = 0 →
    ∃ b, Represents (oldVector e r b) i z ∧
      Located e (Y.old r i) (V.slow.old r i) z (Cusp.spot (point e) (r,b))
  moving : ∀ i (z : Fin 2 → K), z 0 = 0 → eval z (residualBase (Y.first i)) = 0 →
    ∃ b, Represents (SlowContacts.endVector (point e) b) i z ∧
      Located e (Y.first i) (V.slow.first i) z (branch (point e) (none,b))

theorem framed_atlas (l : Classified V P₀ y₀ W₀) : Atlas V := by
  have a := Splice.splice l.toMarkChanges
  refine ⟨a,?_,?_,?_⟩
  · intro i z h k
    obtain ⟨ν,M,n,r,g⟩ := plane_frame l.toOrigins l.degree i h k
    exact ⟨ν,n,r,k,(a.plane i).same,M,g⟩
  · intro r i z h k
    obtain ⟨b,M,u,g⟩ := old_frame l.toOrigins r i h k
    exact ⟨b,u,k,(a.old r i).same,M,g⟩
  intro i z h k
  obtain ⟨b,M,u,g⟩ := first_frame V i h k
  exact ⟨b,u,k,(a.first i).same,M,g⟩
end
end EPI.Incidence.Coble.LabelFrame
