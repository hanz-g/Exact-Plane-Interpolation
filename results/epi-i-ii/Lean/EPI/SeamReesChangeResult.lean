import EPI.SeamReesChangeMarks

/-! Existence of the unique normal transitions to the affine plane for both charts at every moving mark. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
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

structure MarkChanges (V : Cover Y s) (W : Ten → Fin 2 → PowerSeries K) : Prop where
  marks : ∀ j, ArcPoint (W j) (site (point e) j) (v₀ j)
  first : ∀ i, ∃! b, RadialPair V.more.affineFast (Y.first i) V.more.affineSlow
    (V.slow.first i) (W 0) i 23 1 b
  old : ∀ r i, ∃! b, RadialPair V.more.affineFast (Y.old r i) V.more.affineSlow
    (V.slow.old r i) (W (indexOf r)) i 21 2 b

theorem all_marks [CharZero K] (H : LocalModel e v₀ q s L₀ Y) :
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover Y (μ • s), ∃ W, MarkChanges V W := by
  obtain ⟨μ,n,⟨V⟩⟩ := H.covers
  have b : μ • s ∈ sections v₀ slow := Submodule.smul_mem _ μ H.slow_actual.mem
  choose W d using fun i => (arc_point (mark_coord H.rigid.1.marks i)).exists
  exact ⟨μ,n,V,W,d,first_change V H.fast_mem b (d 0),fun r =>
    old_change V H.fast_mem b (d (indexOf r))⟩

theorem complex_changes :
    ∃ v₀ q s P Y, LocalModel (Marked.embed ℂ) v₀ q s P Y ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover Y (μ • s), ∃ W, MarkChanges V W := by
  obtain ⟨v₀,q,s,P,Y,d⟩ := complex_model
  exact ⟨v₀,q,s,P,Y,d,all_marks d⟩

end
end EPI.Incidence.Coble.ReesChange
