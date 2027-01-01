import EPI.SeamReconstructKernel

/-! Quotient by the base parameter and quotient by a pair of equations commute over any specialization with the specified kernel. -/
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

theorem mod_one {φ : A →+* R} (a : Function.Surjective φ) (h x : A) :
    hypMap (φ h) (φ x) = 0 ↔ ∃ r, φ (x-h*r) = 0 := by
  rw [hypMap,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨u,k⟩
    obtain ⟨t,rfl⟩ := a u
    exact ⟨t,by rw [map_sub,map_mul,k,sub_self]⟩
  rintro ⟨r,w⟩
  rw [map_sub,map_mul,sub_eq_zero] at w
  exact ⟨_,w⟩

abbrev reducePair (h f g : A) : A →+* Hyp (SeamFlat.push f g h) :=
  (hypMap (SeamFlat.push f g h)).comp (SeamFlat.push f g)

theorem triple (h f g x : A) :
    reducePair h f g x = 0 ↔ ∃ y z, h ∣ x-(y*f+z*g) := by
  have b : Function.Surjective (SeamFlat.push f g) := Ideal.Quotient.mk_surjective
  rw [reducePair,RingHom.comp_apply,mod_one b]
  constructor
  · rintro ⟨r,p⟩
    obtain ⟨y,z,d⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp p)
    exact ⟨y,z,r,by rw [d];abel⟩
  rintro ⟨y,z,r,p⟩
  refine ⟨r,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_pair.mpr ⟨y,z,?_⟩)⟩
  rw [← p]
  abel

theorem after_reduction (k : Specialization σ h) (f g : A) :
    ∃ e : Hyp (SeamFlat.push f g h) ≃+* SliceRing (σ f) (σ g),
      ∀ x, e (reducePair h f g x) = SeamFlat.push (σ f) (σ g) (σ x) := by
  let v := (SeamFlat.push (σ f) (σ g)).comp σ
  have t : Function.Surjective v := by
    intro y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a,rfl⟩ := k.onto b
    exact ⟨a,rfl⟩
  have r : Function.Surjective (reducePair h f g) :=
    by
      intro y
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨a,rfl⟩
  have b (x) : reducePair h f g x = 0 ↔ v x = 0 := by
    rw [triple]
    change _ ↔ SeamFlat.push _ _ (σ x) = 0
    rw [mod_pair k.onto]
    simp only [k.exact]
  obtain ⟨e,l,_⟩ := same_kernel r t b
  exact ⟨e,l⟩
end
end EPI.Incidence.Coble.Reconstruct
