import EPI.SeamReconstructOverlap

/-! The reciprocal change on actual localized rings is forced by scaling of the homogeneous equation. The base parameter need not be invertible. -/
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

def opposite : Face → Face
  | .old => .bridge
  | .bridge => .old

theorem rescaled {x y : A} (k : ModelPoint S p x y) (t : A) :
    ModelPoint S p (t*x) (t*y) := by
  obtain ⟨a,b⟩ := k
  constructor
  · unfold ReesChange.On at a ⊢
    rw [mul_left_comm, a,mul_left_comm]
  unfold Vanishes at b ⊢
  rw [Bridge.pair_scale (poly_hom S.layer |>.map p),b,mul_zero]

theorem opposite_point {x t : A} (u : t*x = 1)
    (p : Plane K →+* A) (i : Face)
    (w : ModelPoint S p (leftCoord i x) (rightCoord i x)) :
    ModelPoint S p (leftCoord (opposite i) t) (rightCoord (opposite i) t) := by
  have a := rescaled w t
  cases i <;> simp only [opposite,leftCoord,rightCoord,mul_one,u] at a ⊢ <;> exact a

def Reverses (S : Expansion K m) (i j : Face)
    (τ : Intersection S i →+* Intersection S j) :=
  τ.comp (anchor S i) = anchor S j ∧ τ (ratio S i) * ratio S j = 1

theorem reverse_exists (S : Expansion K m) (i : Face) :
    ∃ τ, Reverses S (opposite i) i τ := by
  obtain ⟨t,n⟩ := isUnit_iff_exists_inv.mp (ratio_unit S i)
  have h : t * ratio S i = 1 := (mul_comm _ _).trans n
  have u := IsUnit.of_mul_eq_one _ h
  obtain ⟨τ,⟨a,b⟩,_⟩ := in_model_lift u
    (opposite_point h (anchor S i) i (in_model S i))
  exact ⟨τ,a,by rw [b];exact h⟩
end
end EPI.Incidence.Coble.Reconstruct
