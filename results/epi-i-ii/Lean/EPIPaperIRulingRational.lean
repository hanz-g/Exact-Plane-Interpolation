import EPIPaperIRulingAffineBase

/-! A point of the center lifts to an actual K-valued coordinate, rather than a twisted field map. -/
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

variable {X : Scheme.{u}} {i₀ : SpecOf A ⟶ X}
variable {φ : X ⟶ SpecOf K} {h₀ : X ⟶ U} {x₀ : SpecOf K ⟶ X}
open EPI.Incidence.Coble.JacobianOpen (fieldPoint atCoord)

variable {π : U ⟶ SpecOf (PowerSeries K)}
abbrev specialMap (K : Type u) [Field K] : SpecOf K ⟶ SpecOf (PowerSeries K) := ofRing (PowerSeries.constantCoeff (R:=K))

theorem Centered.over_field (c : Centered F p q w (ProjectiveRows.closed γ) (i₀ ≫ h₀))
    (a : p ≫ π = q ≫ Copies.projection (PowerSeries K) (Plane K))
    (d : h₀ ≫ π = φ ≫ specialMap K) :
    i₀ ≫ φ = ofRing (γ.comp MvPolynomial.C) := by
  have : IsClosedImmersion (specialMap K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  rw [← cancel_mono (specialMap K),Category.assoc,← d,← Category.assoc,← c.point,Category.assoc,a]
  exact c.scalar

theorem rational_in (g : i₀ ≫ φ = ofRing (γ.comp MvPolynomial.C))
    (j : ofRing κ ≫ i₀ = x₀) (p : x₀ ≫ φ = 𝟙 _) :
    ∃ z : Fin 2 → K, κ.comp γ = MvPolynomial.eval z := by
  have a : (κ.comp γ).comp (MvPolynomial.C : K →+* Bin K) = RingHom.id K := by
    apply faithful
    rw [RingHom.comp_assoc,← compose,← g,← Category.assoc,j,p]
    exact (Spec.map_id _).symm
  exact eval_point (fun _ => DFunLike.congr_fun a _)

abbrev chartPoint (z : Fin 2 → K) : SpecOf (Plane K) :=
  ofRing (ProjectiveRows.closed (MvPolynomial.eval z)) (fieldPoint K)

theorem Centered.read_point (c : Centered F p q w (ProjectiveRows.closed γ) b)
    (p₀ : κ.comp γ = MvPolynomial.eval z₀) :
    q (w (ofRing κ (fieldPoint K))) = chartPoint z₀ := by
  change (ofRing κ ≫ w ≫ q) (fieldPoint K) = _
  rw [c.chart,compose,chartPoint,← p₀]
  rfl

end
end EPI.Incidence.Coble.RulingPoint
