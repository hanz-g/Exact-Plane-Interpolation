import EPI.SeamFlatSpace

/-! Recover the homogeneous normal coordinates and the original equation on every ring-valued point of an ambient face. -/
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

def leftCoord (i : Face) (t : A) : A :=
  match i with
  | .old => 1
  | .bridge => t

def rightCoord (i : Face) (t : A) : A :=
  match i with
  | .old => t
  | .bridge => 1

def scale (i : Face) (S : Expansion K m) : Plane K :=
  match i with
  | .old => S.base
  | .bridge => stepOnPlane K

def baseMap (ρ : Ambient K →+* A) : Plane K →+* A := ρ.comp C

variable {ρ : Ambient K →+* A}

theorem chart_eval (ρ : Ambient K →+* A) (i : Face) (S : Expansion K m) :
    ρ (divisor i S) = atPair (leftCoord i (ρ X)) (rightCoord i (ρ X))
      (MvPolynomial.map (baseMap ρ) (Seam.polynomial S.layer)) := by
  cases i <;>
    simp only [divisor,chartForm,map_sum,map_mul,map_pow,exponent,leftCoord,rightCoord,
      baseMap,Seam.polynomial,Seam.binary_monomial,MvPolynomial.map_X,MvPolynomial.map_C,
      pair_const,pair_left,pair_right,RingHom.comp_apply,one_pow,mul_one]

theorem scaled (r : ρ (space i S) = 0) :
    baseMap ρ (scale i S) * leftCoord i (ρ X) = baseMap ρ S.base ∧
    baseMap ρ (scale i S) * rightCoord i (ρ X) = baseMap ρ (stepOnPlane K) := by
  cases i <;> rw [space,map_sub,map_mul,sub_eq_zero] at r
  · exact ⟨mul_one _,r⟩
  exact ⟨r,mul_one _⟩

theorem whole_factor (r : ρ (space i S) = 0) :
    baseMap ρ (whole S) = baseMap ρ (scale i S) ^ m * ρ (divisor i S) := by
  obtain ⟨a,b⟩ := scaled r
  rw [whole,form_value,chart_eval,← a]
  change atPair _ (baseMap ρ (stepOnPlane K)) _ = _
  rw [← b]
  exact Bridge.pair_scale (ReesChange.form_degree (baseMap ρ) S) _ _ _
end
end EPI.Incidence.Coble.SeamFlat
