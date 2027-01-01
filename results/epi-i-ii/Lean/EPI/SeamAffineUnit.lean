import EPI.SeamAffineTangent

/-! No common base factor survives on the entire directional chart, including points in it that map to a different marked point. -/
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

variable {W : Fin 2 → PowerSeries K} {β : Plane K}

theorem radial_unit [CharZero K] [IsAlgClosed K]
    (r : PowerSeries.constantCoeff ∘ W = markCoordinate p)
    (t : Transition S T (radial W i) (X 0 ^ 2) β (X 0 ^ n))
    (a : ∀ z, ¬ OnMark (point e) (vector z .front) → regular S z)
    (b : ∀ z, z 0 = 0 → regular T z) (g : Guard T D) : IsUnit D := by
  apply unit_of_few (u:=fun k => directionSlot p i (slot .front (site (point e) k)))
    (ne_zero_of_dvd_ne_zero t.smooth g.base)
  intro z l
  have u : z 0 ≠ 0 := fun k => g.avoids (b z k) l
  have f : D ∣ blow p i (residualBase S) := by
    rw [radial_center r t]
    exact dvd_mul_of_dvd_right g.base _
  have q : D ∣ (X 0 ^ 2 : Bin K)^m * blow p i (residualRows S 0) := by
    rw [radial_leading r t]
    exact dvd_mul_of_dvd_right g.leading _
  have w : eval z ((X 0 ^ 2 : Bin K)^m) ≠ 0 := by
    rw [map_pow,map_pow,eval_X]
    exact pow_ne_zero _ (pow_ne_zero _ u)
  obtain ⟨s,o,d⟩ := forces_tangent l f u w q
  have y : OnMark (point e) (vector (source p i z) .front) := by
    by_contra k
    exact (a _ k).transverse s o d
  obtain ⟨j,h⟩ := marked_slot y
  exact ⟨j,(retrieve p i u).trans (congrArg (directionSlot p i) h)⟩
end
end EPI.Incidence.Coble.SeamAffine
