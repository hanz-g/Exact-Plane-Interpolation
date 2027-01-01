import EPI.SeamFlatPoint

/-! Flat and Cartier presentations on neighborhoods of all representatives of the same classified model over the original parameter. -/
namespace EPI.Incidence.Coble.SeamFlat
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {P₀ : Fin 2 → Geometric K} {y₀ : Input → PowerSeries K}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]

theorem classified_flat (V : Cover Y s) (a : Classified V P₀ y₀ W₀) :
    ∃ U, Classified V P₀ y₀ W₀ ∧ Atlas V U := by
  obtain ⟨U,l⟩ := atlas V
  exact ⟨U,a,l⟩

theorem geometric_flat (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W U,
        Classified V P y W ∧ Atlas V U := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c⟩ := geometric_classified e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,classified_flat V c⟩

theorem complex_flat :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W U,
        Classified V P y W ∧ Atlas V U := geometric_flat _
end
end EPI.Incidence.Coble.SeamFlat
