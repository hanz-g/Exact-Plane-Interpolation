import EPIPaperIRulingBridgeRange

/-! The complement of the old point in an exceptional fibre represents the affine line, naturally on all algebras. -/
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

structure Axis (J : U.IdealSheafData) (O : J.blowup.IdealSheafData)
    (b : SpecOf A ⟶ U) where
  atValue : ∀ {R : Type u} [CommRing R], (A →+* R) → R → (SpecOf R ⟶ J.blowup)
  projects : ∀ {R : Type u} [CommRing R] (σ : A →+* R) x,
    atValue σ x ≫ J.blowupToBase = ofRing σ ≫ b
  avoids : ∀ {R : Type u} [CommRing R] (σ : A →+* R) x, O.comap (atValue σ x) = ⊤
  inj : ∀ {R : Type u} [CommRing R] (σ : A →+* R), Function.Injective (atValue σ)
  all : ∀ {R : Type u} [CommRing R] (σ : A →+* R) (z : SpecOf R ⟶ J.blowup),
    z ≫ J.blowupToBase = ofRing σ ≫ b → O.comap z = ⊤ → ∃ y, atValue σ y = z
  natural : ∀ {R L : Type u} [CommRing R] [CommRing L] (σ : A →+* R) x (f : R →+* L),
    ofRing f ≫ atValue σ x = atValue (f.comp σ) (f x)

variable {O : J.blowup.IdealSheafData} {b : SpecOf A ⟶ U}
def Describes (r : Roof J (baseCentre S) p q) (C : Charts S) (w : SpecOf A ⟶ Y)
    (ρ : Plane K →+* A) (l : Axis J O b) :=
  ∀ {R : Type u} [CommRing R] (σ : A →+* R) x,
    Read r C (ofRing σ ≫ w) (σ.comp ρ) (l.atValue σ x) .bridge x

theorem Read.unique {Q : SpecOf A ⟶ J.blowup} (a : Entire S)
    (v : Read r C w ρ P i x) (z : Read r C w ρ Q i y) :
    P = Q ↔ x = y := by
  rw [v.compare a z]
  cases i <;> simp only [leftCoord,rightCoord,mul_one,one_mul]
  exact eq_comm

theorem axes [IsOpenImmersion p] (r : Roof J (baseCentre S) p q) (C : Charts S)
    (a : Entire S) (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (d : D.comap p = (Hypersurface.principal (stepOnPlane K)).comap q)
    (v : O * ModifiedChart.exceptional J = D.comap J.blowupToBase)
    (c : w ≫ q = ofRing ρ) (h : w ≫ p = b) (s : ρ S.base = 0) (t : ρ (stepOnPlane K) = 0) :
    ∃ l : Axis J O b, Describes r C w ρ l := by
  have b' {R : Type u} [CommRing R] (σ : A →+* R) :
      (ofRing σ ≫ w) ≫ q = ofRing (σ.comp ρ) := by rw [Category.assoc,c,compose]
  have e {R : Type u} [CommRing R] (σ : A →+* R) (x : R) :=
    realize r C (b' σ) (by rw [RingHom.comp_apply,s,map_zero])
      (by rw [RingHom.comp_apply,t,map_zero]) .bridge x
  let l {R : Type u} [CommRing R] (σ : A →+* R) (x : R) := (e σ x).choose
  have g {R : Type u} [CommRing R] (σ : A →+* R) (x : R) :
      Read r C (ofRing σ ≫ w) (σ.comp ρ) (l σ x) .bridge x := (e σ x).choose_spec
  refine ⟨⟨@l,?_,?_,?_,?_,?_⟩,@g⟩
  · intro R _ σ x
    rw [(g σ x).base.1,Category.assoc,h]
  · intro R _ σ x
    rw [(g σ x).oldValue a u d v]
    exact ModifiedCentre.unit_ideal isUnit_one
  · intro R _ σ x y k
    exact ((g σ x).unique a (g σ y)).mp k
  · intro R _ σ z j k
    rw [← h,← Category.assoc] at j
    obtain ⟨y,j⟩ := away r C a u d v (b' σ) j k
    exact ⟨y,((g σ y).unique a j).mpr rfl⟩
  intro R L _ _ σ x f
  have j := (g σ x).change f
  rw [← Category.assoc,compose] at j
  exact (j.unique a (g (f.comp σ) (f x))).mpr rfl

end
end EPI.Incidence.Coble.RulingPoint
