import EPI.SeamReconstructCompare

/-! The bridge face is the full generic chart. The old face adds only the open where J is a unit, which is also recovered integrally off the center. -/
namespace EPI.Incidence.Coble.Reconstruct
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
open EPI.Incidence.Coble.SeamAffine
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

variable {p : Plane K →+* A} {ρ : Ambient K →+* A}

variable {d₀ d₁ : Plane K}

theorem exceptional_open (S : Expansion K m) (i : Face) :
    Identified S i (scale i S) (scale i S) := by
  have a := chart_unit S i (scale i S)
  have b : IsUnit (localized (whole S) (scale i S) (scale i S)) :=
    restrict_unit (hypMap _) _
  exact identify a a b b

theorem scale_is_unit (τ : Curve S i →+* A)
    (u : IsUnit (τ.comp (over S i) (stepOnPlane K))) :
    IsUnit (τ.comp (over S i) (scale i S)) := by
  have e := (scaled (ρ:=τ.comp (sectionMap S i)) (S:=S) (i:=i) (in_chart τ).1).2
  rw [over_base] at e
  rw [← e] at u
  exact (IsUnit.mul_iff.mp u).1

theorem after_inverting (S : Expansion K m) (i : Face) :
    IsUnit (chart S i (stepOnPlane K) (scale i S)) := by
  let τ := algebraMap (Curve S i) (SourceRing S i (stepOnPlane K))
  exact scale_is_unit (S:=S) (i:=i) τ (chart_unit S i _)

theorem unit_pair {a b : A} (σ : A →+* B) (h : IsUnit (σ (a*b))) :
    IsUnit (σ a) ∧ IsUnit (σ b) := by
  rwa [map_mul,IsUnit.mul_iff] at h

theorem generic_old (S : Expansion K m) :
    Identified S .old (stepOnPlane K) (stepOnPlane K * S.base) := by
  let h := stepOnPlane K
  have v : IsUnit (localized (whole S) (h*S.base) (h*S.base)) :=
    restrict_unit (hypMap _) _
  have a := unit_pair (localized (whole S) (h*S.base)) (a:=h) (b:=S.base) v
  refine identify (after_inverting S .old) ?_ a.2 a.1
  rw [map_mul]
  exact (chart_unit ..).mul (after_inverting S .old)

theorem generic_bridge (S : Expansion K m) :
    Identified S .bridge (stepOnPlane K) (stepOnPlane K) :=
  exceptional_open S .bridge

theorem old_away (S : Expansion K m) : Identified S .old S.base S.base :=
  exceptional_open S .old
end
end EPI.Incidence.Coble.Reconstruct
