import EPIPaperIRulingCopies

/-! One principal neighborhood makes a pair of frames active, a second chooses their projective coordinates. -/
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

theorem principal_open (κ : A →+* K) {s : A} (l : κ s ≠ 0) :
    ∃ (R : Type u) (_ : CommRing R) (σ : A →+* R) (k : R →+* K),
      IsOpenImmersion (ofRing σ) ∧ k.comp σ = κ ∧ IsUnit (σ s) := by
  let L := Localization.Away s
  have h := isUnit_iff_ne_zero.mpr l
  exact ⟨L,inferInstance,algebraMap A L,IsLocalization.Away.lift s h,
    IsOpenImmersion.of_isLocalization (S:=L) s,IsLocalization.Away.lift_comp s h,
    IsLocalization.Away.algebraMap_isUnit s⟩

theorem active_open [IsAlgClosed K] [CharZero K] (l : SplitSections.Basis e F E bad)
    (s : E.base = F.base) (c : γ (residualBase F) = 0)
    (p : κ.comp γ = MvPolynomial.eval z₀) (r : ¬ bad z₀) :
    ∃ (R : Type u) (_ : CommRing R) (σ : A →+* R) (k : R →+* K) (u v : K),
      IsOpenImmersion (ofRing σ) ∧ k.comp σ = κ ∧ Active e F E u v (σ.comp γ) := by
  have eq (w : Bin K) : κ (γ w) = MvPolynomial.eval z₀ w := DFunLike.congr_fun p w
  obtain ⟨ν,d⟩ := l.located z₀ r (by rw [← eq,c,map_zero])
  obtain ⟨t,g,h⟩ := l.choose_open r
  obtain ⟨u,v,m⟩ : ∃ u v : K, Good e F E u v z₀ :=
    (NewtonFrame.cover d).elim (fun x => ⟨_,_,x⟩) (fun x => ⟨_,_,x⟩)
  have n : κ (γ t * γ (NewtonFrame.chart e F E u v).det) ≠ 0 := by
    rw [map_mul,eq,eq]
    exact mul_ne_zero h m
  obtain ⟨R,H,σ,k,q,j,w⟩ := principal_open _ n
  rw [map_mul] at w
  exact ⟨R,H,σ,k,u,v,q,j,ProjectiveRows.active l s (by rw [RingHom.comp_apply,c,map_zero]) g
    (isUnit_of_mul_isUnit_left w) (isUnit_of_mul_isUnit_right w)⟩

end
end EPI.Incidence.Coble.RulingPoint
