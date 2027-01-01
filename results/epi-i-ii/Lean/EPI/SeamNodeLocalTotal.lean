import EPI.SeamNodeLocalBase

/-! The completed total curve, allowing the parameter to vary. Both nodal coordinates are free and the exact base parameter is their product. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {n : ℕ} {σ ψ : PowerSeries K →+* A} {h : A}

variable {m : ℕ} {J : Bin (PowerSeries K)} {D : Fin (m+1) → Bin (PowerSeries K)}

theorem based (l : Thick ρ al) (u : σ.comp PowerSeries.C = al)
    (b : ρ (σ PowerSeries.X) = 0) : ρ.comp σ = PowerSeries.constantCoeff := by
  have k : (ρ.comp σ) PowerSeries.X = 0 := b
  apply determined _ (k.trans PowerSeries.constantCoeff_X.symm)
  · rw [k];exact ⟨1,pow_one _⟩
  ext x
  rw [RingHom.comp_assoc,u,RingHom.comp_apply,l.split,RingHom.comp_apply,PowerSeries.constantCoeff_C]

def Parameters (ρ : A →+* K) := {p : A × A // ρ p.1 = 0 ∧ ρ p.2 = 0}

def Total (ρ : A →+* K) (al : K →+* A) (z : Fin 2 → K) (J : Bin (PowerSeries K))
    (D : Fin (m+1) → Bin (PowerSeries K)) :=
  {p : (PowerSeries K →+* A) × (Fin 2 → A) × A //
    p.1.comp PowerSeries.C = al ∧ ρ.comp p.1 = PowerSeries.constantCoeff ∧
    SeamPoint ρ z (MvPolynomial.map p.1 J) (MvPolynomial.map p.1 ∘ D)
      (p.1 PowerSeries.X) p.2.1 p.2.2}


def totalCoordinates (p : Total ρ al z J D) : A × A :=
  (eval p.val.2.1 (MvPolynomial.map p.val.1 J),p.val.2.2)

theorem parameter_eq (p : Total ρ al z J D) :
    p.val.1 PowerSeries.X = (totalCoordinates p).1 * (totalCoordinates p).2 :=
  p.property.2.2.2.2.1.symm

theorem coords_small (t : AtContact PowerSeries.constantCoeff z J D) (p : Total ρ al z J D) :
    ρ (totalCoordinates p).1 = 0 ∧ ρ (totalCoordinates p).2 = 0 := by
  have q := p.property.2.2
  exact ⟨(map_value q.1 (MvPolynomial.map p.val.1 J)).trans
    (contact_map (σ:=p.val.1) (τ:=ρ) p.property.2.1 t).on_base,q.2.1⟩

end
end EPI.Incidence.Coble.NodeLocal
