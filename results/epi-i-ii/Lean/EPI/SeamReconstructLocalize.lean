import EPI.SeamReconstructOver

/-! Universal property for opening a quotient on the image of a function from its base. -/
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

def restrict (σ : A →+* B) (d : A) : A →+* Localization.Away (σ d) :=
  (algebraMap B (Localization.Away (σ d))).comp σ

theorem restrict_unit (σ : A →+* B) (d : A) : IsUnit (restrict σ d d) :=
  IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (σ d)) (σ d)

theorem restrict_zero (d : A) (l : σ f = 0) : restrict σ d f = 0 := by
  rw [restrict,RingHom.comp_apply,l,map_zero]

theorem extend_unique {φ : A →+* R} (l : IsUnit (φ d))
    (b : ∃! τ : B →+* R, τ.comp σ = φ) :
    ∃! ψ : Localization.Away (σ d) →+* R, ψ.comp (restrict σ d) = φ := by
  obtain ⟨τ,k,u⟩ := b
  have p : IsUnit (τ (σ d)) := by rw [← RingHom.comp_apply,k];exact l
  let ι := algebraMap B (Localization.Away (σ d))
  let ψ : Localization.Away (σ d) →+* R := IsLocalization.Away.lift _ p
  have e : ψ.comp ι = τ := RingHom.ext fun x => IsLocalization.Away.lift_eq _ p x
  refine ⟨ψ,?_,?_⟩
  · change (ψ.comp ι).comp σ = φ
    rw [e,k]
  intro χ t
  exact IsLocalization.ringHom_ext (Submonoid.powers (σ d)) ((u (χ.comp ι) t).trans e.symm)

theorem hypersurface_lift (l : σ f = 0) :
    ∃! ψ : Hyp f →+* B, ψ.comp (hypMap f) = σ := by
  have k : ∀ x ∈ Ideal.span {f}, σ x = 0 := by
    intro x b
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp b
    rw [map_mul,l,zero_mul]
  let ψ : Hyp f →+* B := Ideal.Quotient.lift _ σ k
  have h : ψ.comp (hypMap f) = σ := RingHom.ext fun _ => rfl
  exact ⟨ψ,h,fun _ e => Ideal.Quotient.ringHom_ext (e.trans h.symm)⟩
end
end EPI.Incidence.Coble.Reconstruct
