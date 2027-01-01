import EPIPaperIRulingCentered

/-! Affine base neighborhoods of points lying in a prescribed ambient chart. -/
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

theorem neighborhood_affine (z : SpecOf K ⟶ X) :
    ∃ (R : Type u) (_ : CommRing R) (i : SpecOf R ⟶ X) (k : R →+* K),
      IsOpenImmersion i ∧ ofRing k ≫ i = z := by
  let V := X.affineOpenCover
  obtain ⟨j,y,h⟩ := lift_open V.openCover z
  obtain ⟨k,rfl⟩ := reverse (A:=V.X j) y
  exact ⟨V.X j,inferInstance,V.f j,k,V.map_prop j,h⟩

theorem neighborhood_over (x : SpecOf K ⟶ X) (h : X ⟶ U) (p : Y ⟶ U)
    [IsOpenImmersion p] (o : (x ≫ h) (IsLocalRing.closedPoint K) ∈ Set.range p) :
    ∃ (R : Type u) (_ : CommRing R) (i : SpecOf R ⟶ X) (k : R →+* K) (w : SpecOf R ⟶ Y),
      IsOpenImmersion i ∧ ofRing k ≫ i = x ∧ w ≫ p = i ≫ h := by
  have n := local_range (x ≫ h) p o
  let z := pullback.lift x (IsOpenImmersion.lift p (x ≫ h) n)
    (IsOpenImmersion.lift_fac p (x ≫ h) n).symm
  obtain ⟨R,H,i,k,b,t⟩ := neighborhood_affine z
  exact ⟨R,H,i ≫ pullback.fst h p,k,i ≫ pullback.snd h p,inferInstance,
    by rw [← Category.assoc,t];exact pullback.lift_fst ..,
    by rw [Category.assoc,Category.assoc,pullback.condition]⟩

end
end EPI.Incidence.Coble.RulingPoint
