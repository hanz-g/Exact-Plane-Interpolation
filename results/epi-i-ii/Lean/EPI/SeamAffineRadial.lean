import EPI.SeamAffineSlots

/-! The leading coefficient transforms with radial exponent n minus twice the normal degree. This follows from the two original equations before any localization. -/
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

theorem plane_unit [CharZero K] [IsAlgClosed K] (g : Guard S D)
    (h : ∀ z, ¬ OnMark (point e) (vector z j) → regular S z) : IsUnit D := by
  obtain ⟨y,k⟩ := off_sample e j
  apply unit_of_few (u:=fun t => slot j (site (point e) t))
    (ne_zero_of_dvd_ne_zero (central_ne (h y k)) g.base)
  intro z l
  apply marked_slot
  by_contra b
  exact g.avoids (h z b) l

theorem radial_center (r : PowerSeries.constantCoeff ∘ W = markCoordinate p)
    (t : Transition S T (radial W i) (X 0 ^ 2) β (X 0 ^ n)) :
    blow p i (residualBase S) = X 0 ^ 2 * residualBase T := by
  have f := congrArg (MvPolynomial.map PowerSeries.constantCoeff) t.base
  rw [radial_field _ r,map_add,map_mul,map_mul,map_pow,map_X,map_C,
    PowerSeries.constantCoeff_X,map_zero,mul_zero,add_zero] at f
  exact f

theorem radial_leading (r : PowerSeries.constantCoeff ∘ W = markCoordinate p)
    (t : Transition S T (radial W i) (X 0 ^ 2) β (X 0 ^ n)) :
    (X 0 ^ 2 : Bin K)^m * blow p i (residualRows S 0) =
      X 0 ^ n * residualRows T 0 := by
  have f := congrArg (MvPolynomial.map PowerSeries.constantCoeff) t.curve
  rw [radial_field _ r,map_mul,map_pow,map_X,CenterMeet.reduction,
    CenterMeet.reduction,map_mul,map_pow,radial_center r t,mul_pow] at f
  apply mul_right_cancel₀ (pow_ne_zero m t.smooth)
  linear_combination f
end
end EPI.Incidence.Coble.SeamAffine
