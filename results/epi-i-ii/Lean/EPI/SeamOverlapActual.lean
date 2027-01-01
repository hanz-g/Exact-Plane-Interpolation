import EPI.SeamOverlapReverse

/-! The two exceptional charts at each of the ten actual marks glue across the whole nonzero-angle open. -/
namespace EPI.Incidence.Coble.Overlap
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {i : Fin 2} {p : K × K} {z : Fin 2 → K}
variable {w : Fin 2 → PowerSeries K} {p' : Geometric K × Geometric K}
variable {S T : Expansion K m} {q : Bin (Geometric K)} {f : Bin K}

variable {U : Expansion K m} {φ ψ : Plane K →+* Plane K} {ρ : Plane K →+* A}
variable {a₀ b₀ d₀ a₁ b₁ d₁ : Plane K}

variable {S₁ T₁ : Expansion K 11} {S₂ T₂ : Expansion K 1}
variable {s : Bin (Geometric K)} {n₁ n₂ : ℕ}

open Image FastCurve
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {r : Fin 9} {L₀ : Fin 2 → Geometric K}

variable {t k : A} {ξ : Plane K →+* A}

variable {b₂ : Plane K} {U₁ : Expansion K 11} {U₂ : Expansion K 1}

variable {b' c' : Inverted K}

variable {W : Ten → Fin 2 → PowerSeries K}
structure Interchanges (V : Cover Y s) (W : Ten → Fin 2 → PowerSeries K) : Prop
    extends MarkChanges V W where
  first_pair : ∀ i, ∃! b, Paired (Y.first i) (Y.first i.rev) (V.slow.first i)
    (V.slow.first i.rev) 23 1 b
  old_pair : ∀ r i, ∃! b, Paired (Y.old r i) (Y.old r i.rev) (V.slow.old r i)
    (V.slow.old r i.rev) 21 2 b

theorem interchanges (l : MarkChanges V W) : Interchanges V W := by
  refine ⟨l,fun i => ?_,fun r i => ?_⟩
  · obtain ⟨_,p,_⟩ := l.first i
    obtain ⟨_,q,_⟩ := l.first i.rev
    exact paired p q (V.slow.first_eq i).base (V.slow.first_eq i.rev).base
  obtain ⟨_,p,_⟩ := l.old r i
  obtain ⟨_,q,_⟩ := l.old r i.rev
  exact paired p q (V.slow.old_eq r i).base (V.slow.old_eq r i.rev).base

theorem marked_overlap [CharZero K] (H : LocalModel e v₀ q s L₀ Y) :
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover Y (μ • s), ∃ W, Interchanges V W := by
  obtain ⟨μ,n,V,W,b⟩ := all_marks H
  exact ⟨μ,n,V,W,interchanges b⟩

theorem complex_overlap :
    ∃ v₀ q s P Y, LocalModel (Marked.embed ℂ) v₀ q s P Y ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover Y (μ • s), ∃ W, Interchanges V W := by
  obtain ⟨v₀,q,s,P,Y,d⟩ := complex_model
  exact ⟨v₀,q,s,P,Y,d,marked_overlap d⟩

end
end EPI.Incidence.Coble.Overlap
