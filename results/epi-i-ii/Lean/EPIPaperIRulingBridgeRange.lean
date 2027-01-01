import EPIPaperIRulingBothTests

/-! Away from the old divisor every exceptional point belongs to the affine normal chart. Check the range on all residue fields. -/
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

theorem all_fields {Z : Scheme.{u}} (g : SpecOf A ⟶ Z) (M : Set Z)
    (l : ∀ {L : Type u} [Field L] (σ : A →+* L), Set.range (ofRing σ ≫ g) ⊆ M) :
    Set.range g ⊆ M := by
  rintro _ ⟨x,rfl⟩
  let R : Type u := (SpecOf A).residueField x
  let : Field R := inferInstanceAs (Field ((SpecOf A).residueField x))
  obtain ⟨σ,h⟩ := reverse (A:=A) (B:=R) ((SpecOf A).fromSpecResidueField x)
  apply l (L:=R) σ
  refine ⟨IsLocalRing.closedPoint R,?_⟩
  exact (congrArg (fun k : SpecOf R ⟶ SpecOf A => (k ≫ g) (IsLocalRing.closedPoint R)) h).trans
    (congrArg g (Scheme.fromSpecResidueField_apply _ _))

theorem range_comp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    Set.range (a ≫ b) ⊆ Set.range b := Set.range_comp_subset_range a b

theorem Through.range {F : SpecOf A ⟶ Rees (baseCentre S)}
    (d : Through r w P F) (l : Read r C w ρ P i x) :
    Set.range F ⊆ Set.range (C i).patch := by
  obtain ⟨φ,_,_,m⟩ := l
  rw [(d.iff m).mp rfl]
  exact range_comp _ _

open EPI.Incidence.Coble.Hypersurface (principal)
variable {O : J.blowup.IdealSheafData}

theorem away [IsOpenImmersion p] (r : Roof J (baseCentre S) p q) (C : Charts S)
    (a : Entire S) (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (d : D.comap p = (principal (stepOnPlane K)).comap q)
    (v : O * ModifiedChart.exceptional J = D.comap J.blowupToBase)
    (b : w ≫ q = ofRing ρ) (h : P ≫ J.blowupToBase = w ≫ p) (k : O.comap P = ⊤) :
    ∃ x, Read r C w ρ P .bridge x := by
  obtain ⟨F,l⟩ := to_affine r h
  apply read_of r C l b
  apply all_fields
  intro L _ σ
  have m := l.change σ
  have e : (ofRing σ ≫ w) ≫ q = ofRing (σ.comp ρ) := by rw [Category.assoc,b,compose]
  obtain ⟨i,x,z⟩ := covers_lifts r C e m.over.1
  cases i with
  | bridge => exact m.range z
  | old =>
    have n : x ≠ 0 := by
      intro t
      have w' := (z.old a u d v).mpr (show rightCoord .old x = 0 from t)
      rw [le_ker_iff_comap_eq_bot,comap_comp,k,comap_top] at w'
      have w'' : principal (1 : L) = ⊥ := (ModifiedCentre.unit_ideal isUnit_one).trans w'
      exact one_ne_zero ((principal_bot _).mp w'')
    obtain ⟨φ,_,y,g⟩ := z
    rw [(m.iff g).mp rfl]
    have s : IsUnit (φ (onFace .old S X)) := y.symm ▸ isUnit_iff_ne_zero.mpr n
    obtain ⟨ψ,j⟩ := (from_open _ _ (ambient_overlap (C .old) (C .bridge)) φ).mpr s
    rw [j]
    exact range_comp _ _

end
end EPI.Incidence.Coble.RulingPoint
