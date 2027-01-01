import EPI.SeamProjectiveRays

/-! The ring tests on the actual opens follow from their defining invertibility conditions over any base ring. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

variable {d : Bin K} {bad : (Fin 2 → K) → Prop}

theorem through_basic (p : ρ (residualBase D) = 0) (q : IsUnit (ρ d)) :
    ∃ φ : Basic D d →+* A, φ.comp (basicMap D d) = ρ := by
  let g : CenterRing D →+* A := Ideal.Quotient.lift _ ρ (by
    intro t h
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,p,zero_mul])
  have t : IsUnit (g (SplitSections.quotient D d)) := q
  let ψ := IsLocalization.Away.lift (S:=Basic D d) (SplitSections.quotient D d) t
  have w : ψ.comp (algebraMap (CenterRing D) (Basic D d)) = g :=
    IsLocalization.Away.lift_comp _ t
  refine ⟨ψ,?_⟩
  rw [basicMap,← RingHom.comp_assoc,w]
  rfl

theorem active [CharZero K] [IsAlgClosed K] (l : SplitSections.Basis e D E bad)
    (r : E.base = D.base) (p : ρ (residualBase D) = 0)
    (k : Avoids bad d) (g : IsUnit (ρ d)) (u : IsUnit (baseDet e D E ρ x y)) :
    Active e D E x y ρ := by
  obtain ⟨φ,t⟩ := through_basic p g
  refine ⟨?_,p,r⟩
  have h : IsUnit (φ (baseDet e D E (basicMap D d) x y)) := by
    rw [baseDet,← RingHom.comp_apply,t]
    exact u
  have f := l.base_change k φ h
  rwa [t] at f
end
end EPI.Incidence.Coble.ProjectiveRows
