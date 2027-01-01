import EPI.SeamReconstructOriginal

/-! The intersection algebra represents unit-ratio model points on either normal face. -/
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

abbrev Intersection (S : Expansion K m) (i : Face) :=
  Region (space i S) (divisor i S) X

def toIntersection (S : Expansion K m) (i : Face) : Ambient K →+* Intersection S i :=
  descend (space i S) (divisor i S) X

def anchor (S : Expansion K m) (i : Face) : Plane K →+* Intersection S i :=
  baseMap (toIntersection S i)

def ratio (S : Expansion K m) (i : Face) : Intersection S i := toIntersection S i X

theorem ratio_unit (S : Expansion K m) (i : Face) : IsUnit (ratio S i) :=
  (descend_kills (space i S) (divisor i S) X).2.2

theorem in_model (S : Expansion K m) (i : Face) :
    ModelPoint S (anchor S i) (leftCoord i (ratio S i)) (rightCoord i (ratio S i)) := by
  apply (represents (toIntersection S i) S i).mp
  obtain ⟨w,y,_⟩ := descend_kills (space i S) (divisor i S) X
  exact (descent i S).mpr ⟨w,y⟩

theorem ring_ext {τ ψ : Intersection S i →+* A}
    (w : τ.comp (anchor S i) = ψ.comp (anchor S i)) (y : τ (ratio S i) = ψ (ratio S i)) :
    τ = ψ := by
  apply descend_ext
  exact Polynomial.ringHom_ext (fun _ => DFunLike.congr_fun w _) y

theorem in_model_lift {x : A} (q : IsUnit x)
    (w : ModelPoint S p (leftCoord i x) (rightCoord i x)) :
    ∃! τ : Intersection S i →+* A, τ.comp (anchor S i) = p ∧ τ (ratio S i) = x := by
  let l := Polynomial.eval₂RingHom p x
  have b : baseMap l = p := RingHom.ext fun _ => Polynomial.eval₂_C _ _
  have t : l X = x := Polynomial.eval₂_X _ _
  have d := represents l S i
  rw [descent,b,t] at d
  obtain ⟨f,g⟩ := d.mpr w
  obtain ⟨τ,h,_⟩ := descend_unique f g (show IsUnit (l X) by rw [t];exact q)
  have a : τ.comp (anchor S i) = p := by
    change baseMap (τ.comp (descend (space i S) (divisor i S) X)) = p
    rw [h,b]
  have j : τ (ratio S i) = x := (DFunLike.congr_fun h X).trans t
  exact ⟨τ,⟨a,j⟩,fun _ r => ring_ext (r.1.trans a.symm) (r.2.trans j.symm)⟩
end
end EPI.Incidence.Coble.Reconstruct
