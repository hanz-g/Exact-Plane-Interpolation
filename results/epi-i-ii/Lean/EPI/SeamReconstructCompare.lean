import EPI.SeamReconstructUniqueness

/-! A common comparison theorem over arbitrary further principal opens, with both maps fixed on every original plane function. -/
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

abbrev SourceRing (S : Expansion K m) (i : Face) (d : Plane K) :=
  Localization.Away (over S i d)

def chart (S : Expansion K m) (i : Face) (d : Plane K) : Plane K →+* SourceRing S i d :=
  restrict (over S i) d

theorem chart_zero (S : Expansion K m) (i : Face) (d : Plane K) :
    chart S i d (whole S) = 0 := by
  have k := pullback (S:=S) (i:=i) (RingHom.id (Curve S i))
  exact restrict_zero d k

theorem chart_unit (S : Expansion K m) (i : Face) (d : Plane K) :
    IsUnit (chart S i d d) := restrict_unit _ _

theorem chart_open (b : p (whole S) = 0) (w : IsUnit (p (scale i S)))
    (q : IsUnit (p d₀)) : OverMap (chart S i d₀) p :=
  extend_unique q (curve_exists w b)

def Identified (S : Expansion K m) (i : Face) (d e : Plane K) :=
  ∃ φ : SourceRing S i d ≃+* Basic (whole S) e,
    (∀ x, φ (chart S i d x) = localized (whole S) e x) ∧
    ∀ x, φ.symm (localized (whole S) e x) = chart S i d x

theorem identify (u : IsUnit (chart S i d₀ (scale i S)))
    (v : IsUnit (chart S i d₀ d₁))
    (r : IsUnit (localized (whole S) d₁ (scale i S)))
    (s : IsUnit (localized (whole S) d₁ d₀)) : Identified S i d₀ d₁ := by
  have t : IsUnit (localized (whole S) d₁ d₁) := restrict_unit (hypMap (whole S)) d₁
  have b := chart_zero S i d₀
  have h := hyper_zero (whole S) d₁
  exact by_universal_property (chart S i d₀) (localized (whole S) d₁)
    (chart_open b u (chart_unit ..)) (hyper_open t h)
    (chart_open h r s) (hyper_open v b)
end
end EPI.Incidence.Coble.Reconstruct
