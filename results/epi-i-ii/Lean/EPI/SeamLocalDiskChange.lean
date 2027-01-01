import EPI.SeamLocalDiskRecover

/-! Functoriality of both smooth charts in the coefficient ring, with the same free coordinate before and after any change of test ring. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

variable {i : Fin 2} {t r : K} {s : A} {E : Fin (m+1) → Bin K}

variable {σ : A →+* B} {τ : B →+* K}

theorem finite_change (q : τ.comp σ = ρ) (p : FinitePoint ρ z t J D h x u) :
    FinitePoint τ z t (MvPolynomial.map σ J) (MvPolynomial.map σ ∘ D) (σ h) (σ ∘ x) (σ u) := by
  obtain ⟨s,b,k,r⟩ := p
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg (fun g : A →+* K => (g : A → K) ∘ x) q).trans s
  · exact (DFunLike.congr_fun q u).trans b
  · rw [← MvPolynomial.map_eval,← map_mul,k]
  · have a := congrArg σ r
    rwa [MvPolynomial.map_eval,layer_map,map_one,map_zero] at a

def lift_change (q : τ.comp σ = ρ) (p : Lift ρ t) : Lift τ t :=
  ⟨σ p.val,(DFunLike.congr_fun q _).trans p.property⟩

def bridge_change (q : τ.comp σ = ρ) (p : FinitePoints ρ z t J D h) :
    FinitePoints τ z t (MvPolynomial.map σ J) (MvPolynomial.map σ ∘ D) (σ h) :=
  ⟨(σ ∘ p.val.1,σ p.val.2),finite_change q p.property⟩

theorem bridge_natural (q : τ.comp σ = ρ) (p : FinitePoints ρ z t J D h) (i : Fin 2) :
    baseProjection i (bridge_change q p) = lift_change q (baseProjection i p) := rfl

theorem old_natural (q : τ.comp σ = ρ) (p : NodeLocal.Points ρ z J D h) (i : Fin 2) :
    oldProjection i (points_map q p) = lift_change q (oldProjection i p) := rfl

end
end EPI.Incidence.Coble.LocalDisk
