import EPI.SeamAffineResult

/-! Over the principal open of its exceptional factor, the affine surface has a unique ratio over every base map. -/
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

def other (i : Face) (S : Expansion K m) : Plane K :=
  match i with
  | .old => stepOnPlane K
  | .bridge => S.base

theorem equation (ρ : Ambient K →+* A) (S : Expansion K m) (i : Face) :
    ρ (space i S) = 0 ↔ baseMap ρ (scale i S) * ρ X = baseMap ρ (other i S) := by
  cases i <;> rw [SeamFlat.space,map_sub,map_mul,sub_eq_zero] <;> rfl

theorem lift_ratio (k : IsUnit (p (scale i S))) :
    ∃! ρ : Ambient K →+* A, baseMap ρ = p ∧ ρ (space i S) = 0 := by
  obtain ⟨t,a⟩ := isUnit_iff_exists_inv.mp k
  let y := t * p (other i S)
  let l : Ambient K →+* A := Polynomial.eval₂RingHom p y
  have b : baseMap l = p := RingHom.ext fun _ => Polynomial.eval₂_C _ _
  have d : l X = y := Polynomial.eval₂_X _ _
  have q : p (scale i S) * y = p (other i S) := by
    dsimp only [y]
    rw [← mul_assoc,a,one_mul]
  refine ⟨l,⟨b,by rw [equation,b,d,q]⟩,?_⟩
  rintro ψ ⟨u,h⟩
  rw [equation,u] at h
  exact Polynomial.ringHom_ext (fun j => DFunLike.congr_fun (u.trans b.symm) j)
    ((k.mul_left_cancel (h.trans q.symm)).trans d.symm)
end
end EPI.Incidence.Coble.Reconstruct
