import EPIPaperIRulingRefine

/-! All twelve projective directions admit normalized lifts on a common open containing the specified point. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.BridgeProduct
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.LabelFrame
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open Polynomial
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type u} [CommRing A] [CommRing B] {x y z : A}
variable {ρ : Plane K →+* A}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec contract Rees)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.PlaneBase (ofRing)

variable {U Y : Scheme.{u}} {J D : U.IdealSheafData}
variable {p : Y ⟶ U} {q : Y ⟶ SpecOf (Plane K)}
variable {r : Roof J (baseCentre S) p q} {C : Charts S}
variable {w : SpecOf A ⟶ Y} {P : SpecOf A ⟶ J.blowup}

variable {O I L : J.blowup.IdealSheafData} {k : SpecOf K ⟶ U}
variable {ξ η : Plane K →+* K}
variable {M N : Axis J O k}
variable {F G : Expansion K 11} {E H : Expansion K 1}

variable {e : FieldOfDefinition →+* K} {w₀ : SpecOf K ⟶ Y}
variable {B₀ D' : U.IdealSheafData}
variable {r₀ : Roof J (baseCentre F) p q} {C₀ : Charts F}
variable {z : SpecOf K ⟶ J.blowup} {x : K}

open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.PolynomialJet Bridge
variable {γ : Bin K →+* A} {δ : Bin K →+* K}
variable {u v : K} {b : SpecOf A ⟶ U}

open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.CenterMeet
variable {bad : (Fin 2 → K) → Prop} {κ : A →+* K} {z₀ : Fin 2 → K}

theorem both_open [IsAlgClosed K] [CharZero K] (l : SplitSections.Basis e F E bad)
    (s : E.base = F.base) (c : γ (residualBase F) = 0)
    (p : κ.comp γ = MvPolynomial.eval z₀) (r : ¬ bad z₀) :
    ∃ (R : Type u) (_ : CommRing R) (σ : A →+* R) (k : R →+* K) (u v : K),
      IsOpenImmersion (ofRing σ) ∧ k.comp σ = κ ∧ Active e F E u v (σ.comp γ) ∧
        (∀ j, OnFace (fastRay e F E u v (σ.comp γ) j)) ∧
        (∀ j, OnFace (slowRay e F E u v (σ.comp γ) j)) := by
  obtain ⟨B,_,σ,k,u,v,o,g,a⟩ := active_open l s c p r
  obtain ⟨f,d,h⟩ := (fast_rays a).neighborhood k
  obtain ⟨b,m,q⟩ := (slow_rays a).neighborhood k
  have n : k (f*b) ≠ 0 := by rw [map_mul];exact mul_ne_zero d m
  obtain ⟨R,H,τ,k',o',g',w⟩ := principal_open _ n
  rw [map_mul] at w
  refine ⟨R,H,τ.comp σ,k',u,v,?_,?_,a.map τ,?_,?_⟩
  · rw [← compose]
    infer_instance
  · rw [← RingHom.comp_assoc,g',g]
  · intro j
    rw [RingHom.comp_assoc,← fast_map]
    exact h τ (isUnit_of_mul_isUnit_left w) j
  intro j
  rw [RingHom.comp_assoc,← slow_map]
  exact q τ (isUnit_of_mul_isUnit_right w) j

theorem eval_point {η : Bin K →+* K} (p : ∀ t, η (MvPolynomial.C t) = t) :
    ∃ z : Fin 2 → K, η = MvPolynomial.eval z := by
  refine ⟨fun i => η (MvPolynomial.X i),MvPolynomial.ringHom_ext ?_ ?_⟩
  · intro a
    rw [p,MvPolynomial.eval_C]
  intro i
  rw [MvPolynomial.eval_X]

end
end EPI.Incidence.Coble.RulingPoint
