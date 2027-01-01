import EPI.SeamReconstructRatio

/-! The original hypersurface has precisely one lift to the strict quotient when the exceptional factor is a unit. -/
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

def over (S : Expansion K m) (i : Face) : Plane K →+* Curve S i :=
  (sectionMap S i).comp C

theorem over_base (τ : Curve S i →+* A) :
    baseMap (τ.comp (sectionMap S i)) = τ.comp (over S i) := rfl

theorem in_chart (τ : Curve S i →+* A) :
    τ.comp (sectionMap S i) (space i S) = 0 ∧ τ.comp (sectionMap S i) (divisor i S) = 0 := by
  simp only [RingHom.comp_apply,(kills S i).1,(kills S i).2,map_zero,and_self]

theorem pullback (τ : Curve S i →+* A) : τ.comp (over S i) (whole S) = 0 := by
  obtain ⟨b,d⟩ := in_chart τ
  have t := whole_factor (ρ:=τ.comp (sectionMap S i)) (S:=S) (i:=i) b
  rw [d,mul_zero,over_base] at t
  exact t

theorem curve_exists (k : IsUnit (p (scale i S))) (h : p (whole S) = 0) :
    ∃! τ : Curve S i →+* A, τ.comp (over S i) = p := by
  obtain ⟨ρ,⟨b,e⟩,l⟩ := lift_ratio k
  have d : ρ (divisor i S) = 0 := by
    have r := whole_factor e
    rw [b,h] at r
    exact (k.pow m).mul_left_cancel (r.symm.trans (mul_zero _).symm)
  obtain ⟨τ,t,u⟩ := (descent i S).mpr ⟨e,d⟩
  refine ⟨τ,by change baseMap (τ.comp (sectionMap S i)) = p; rw [t,b],fun φ y => u φ ?_⟩
  exact l _ ⟨(over_base φ).trans y,(in_chart φ).1⟩
end
end EPI.Incidence.Coble.Reconstruct
