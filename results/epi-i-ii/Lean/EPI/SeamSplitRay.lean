import EPI.SeamSplitPlane

/-! The direction charts include the whole exceptional line and exclude only unblown copies of other marked sites. -/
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

omit [IsAlgClosed K] in
theorem ray_basis (a : Basis e D' E' (excluded e .front))
    (t : RadialPair D' D E' E w i n m g) (r : PowerSeries.constantCoeff ∘ w = markCoordinate p)
    (h : ∀ z : Fin 2 → K, z 0 = 0 → Both D E z)
    (b : ∀ z : Fin 2 → K, z 0 = 0 → eval z (residualBase D) = 0 → ∃ ν, Located e D E z ν) :
    Basis e D E (omitted e p i) := by
  refine ⟨t.fast.smooth,?_,?_,?_⟩
  · refine ⟨fun k => directionSlot p i (slot .front (site (point e) k)),fun z m => ?_⟩
    obtain ⟨j,q⟩ := marked_slot m.2
    exact ⟨j,(retrieve p i m.1).trans (congrArg (directionSlot p i) q)⟩
  · intro z o
    by_cases l : z 0 = 0
    · exact (h z l).2.1.base
    exact nonsingular_ray r t (a.smooth _ (fun d => o ⟨l,d⟩)) l
  intro z o k
  by_cases l : z 0 = 0
  · exact b z l k
  obtain ⟨ν,v⟩ := a.located _ (fun d => o ⟨l,d⟩) (radial_model t r k)
  exact ⟨ν,radial_located t r v l k (h 0 rfl).1⟩
end
end EPI.Incidence.Coble.SplitSections
