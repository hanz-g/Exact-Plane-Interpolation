import EPI.SeamNodeLocalEquiv

/-! The node description commutes with all local base changes that preserve the residue field. -/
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

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

variable {τ : B →+* K} {bl : K →+* B} {σ : A →+* B}

theorem contact_map (q : τ.comp σ = ρ) (t : AtContact ρ z J D) :
    AtContact τ z (MvPolynomial.map σ J) (MvPolynomial.map σ ∘ D) := by
  simp only [AtContact,Function.comp_apply,MvPolynomial.map_map,q]
  exact t

theorem point_map (q : τ.comp σ = ρ) (p : SeamPoint ρ z J D h x v) :
    SeamPoint τ z (MvPolynomial.map σ J) (MvPolynomial.map σ ∘ D) (σ h) (σ ∘ x) (σ v) := by
  obtain ⟨s,b,k,t⟩ := p
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg (fun g : A →+* K => (g : A → K) ∘ x) q).trans s
  · exact (DFunLike.congr_fun q v).trans b
  · rw [← MvPolynomial.map_eval,← map_mul,k]
  · have r := congrArg σ t
    rwa [MvPolynomial.map_eval,layer_map,map_one,map_zero] at r

def node_map (q : τ.comp σ = ρ) (p : Node ρ h) : Node τ (σ h) :=
  ⟨(σ p.val.1,σ p.val.2),(DFunLike.congr_fun q _).trans p.property.1,
    (DFunLike.congr_fun q _).trans p.property.2.1,
    (map_mul σ _ _).symm.trans (congrArg σ p.property.2.2)⟩

def points_map (q : τ.comp σ = ρ) (p : Points ρ z J D h) :
    Points τ z (MvPolynomial.map σ J) (MvPolynomial.map σ ∘ D) (σ h) :=
  ⟨(σ ∘ p.val.1,σ p.val.2),point_map q p.property⟩

theorem natural (q : τ.comp σ = ρ) (t : AtContact ρ z J D) (p : Points ρ z J D h) :
    project (contact_map q t) (points_map q p) = node_map q (project t p) :=
  Subtype.ext (Prod.ext (MvPolynomial.map_eval _ _ _).symm rfl)

end
end EPI.Incidence.Coble.NodeLocal
