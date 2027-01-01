import EPI.SeamSplitOpen

/-! The classified arc has reduced centers and a cover by principal opens with polynomially split fast and slow equations. -/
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

theorem geometric_split [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Bases V := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d⟩ := geometric_labels e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,d,bases d c.toMarkChanges⟩

theorem complex_split :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ Bases V := geometric_split _
end
end EPI.Incidence.Coble.SplitSections
