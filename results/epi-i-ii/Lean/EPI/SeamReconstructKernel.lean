import EPI.SeamReconstructReciprocal

/-! Kernels of a pair of equations after a surjective change of coefficients. A reusable comparison of quotient presentations. -/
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

theorem over_kernel {u : A →+* B} {v : A →+* R}
    (l : Function.Surjective u) (k : ∀ x, u x = 0 → v x = 0) : OverMap u v := by
  let t : {f : A →+* R // RingHom.ker u ≤ RingHom.ker f} :=
    ⟨v,fun {x} h => k x h⟩
  let w := u.liftOfSurjective l t
  have d : w.comp u = v := RingHom.liftOfSurjective_comp u l t
  refine ⟨w,d,?_⟩
  intro a r
  apply RingHom.ext
  intro b
  obtain ⟨c,rfl⟩ := l b
  exact DFunLike.congr_fun (r.trans d.symm) c

theorem same_kernel {u : A →+* B} {v : A →+* R}
    (l : Function.Surjective u) (r : Function.Surjective v)
    (k : ∀ x, u x = 0 ↔ v x = 0) :
    ∃ e : B ≃+* R, (∀ x, e (u x) = v x) ∧ ∀ x, e.symm (v x) = u x :=
  by_universal_property u v (over_kernel l (fun _ => id)) (over_kernel r (fun _ => id))
    (over_kernel l (fun x => (k x).mp)) (over_kernel r (fun x => (k x).mpr))

theorem mod_pair {φ : A →+* R} (a : Function.Surjective φ) (f g x : A) :
    SeamFlat.push (φ f) (φ g) (φ x) = 0 ↔
      ∃ y z : A, φ (x-(y*f+z*g)) = 0 := by
  rw [SeamFlat.push,Ideal.Quotient.eq_zero_iff_mem,pairIdeal,Ideal.mem_span_pair]
  constructor
  · rintro ⟨u,v,w⟩
    obtain ⟨y,rfl⟩ := a u
    obtain ⟨z,rfl⟩ := a v
    exact ⟨y,z,by rw [map_sub,map_add,map_mul,map_mul,w,sub_self]⟩
  rintro ⟨y,z,w⟩
  rw [map_sub,map_add,map_mul,map_mul,sub_eq_zero] at w
  exact ⟨_,_,w.symm⟩
end
end EPI.Incidence.Coble.Reconstruct
