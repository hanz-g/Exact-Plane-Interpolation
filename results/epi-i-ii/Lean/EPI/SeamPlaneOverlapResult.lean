import EPI.SeamPlaneOverlapCombined

/-! All standard plane intersections, all radial chart intersections and the two polar charts at each of the ten actual marks. -/
namespace EPI.Incidence.Coble.PlaneOverlap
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
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {W : Ten → Fin 2 → PowerSeries K} {P₀ : Fin 2 → Geometric K}

structure Compatible (V : Cover Y s) (W : Ten → Fin 2 → PowerSeries K) : Prop
    extends Interchanges V W where
  planes : ∀ i j, Front V i j

theorem compatible [CharZero K] [IsAlgClosed K] (H : LocalModel e v₀ q s P₀ Y) :
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover Y (μ • s), ∃ W, Compatible V W := by
  obtain ⟨μ,n,V,W,b⟩ := marked_overlap H
  have a : μ • s ∈ sections v₀ slow := Submodule.smul_mem _ μ H.slow_actual.mem
  exact ⟨μ,n,V,W,b,fronts V (mem_sections.mp H.fast_mem).1 (mem_sections.mp a).1⟩

theorem complex_compatible :
    ∃ v₀ q s P Y, LocalModel (Marked.embed ℂ) v₀ q s P Y ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover Y (μ • s), ∃ W, Compatible V W := by
  obtain ⟨v₀,q,s,P,Y,d⟩ := complex_model
  exact ⟨v₀,q,s,P,Y,d,compatible d⟩

end
end EPI.Incidence.Coble.PlaneOverlap
