import EPIPaperIRulingCompare

/-! Two Cartesian squares compare points of the global modification and the Rees scheme with a common original open. -/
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

def Through (r : Roof J (baseCentre S) p q) (w : SpecOf A ⟶ Y)
    (P : SpecOf A ⟶ J.blowup) (F : SpecOf A ⟶ Rees (baseCentre S)) : Prop :=
  ∃ l : SpecOf A ⟶ (J.comap p).blowup, l ≫ (J.comap p).blowupToBase = w ∧
    l ≫ r.ambient = P ∧ l ≫ r.affine = F

variable {F G : SpecOf A ⟶ Rees (baseCentre S)}

theorem to_affine (r : Roof J (baseCentre S) p q)
    (h : P ≫ J.blowupToBase = w ≫ p) : ∃ F, Through r w P F :=
  ⟨_,r.down.lift w P h.symm,r.down.lift_fst _ _ _,r.down.lift_snd _ _ _,rfl⟩

theorem to_global (r : Roof J (baseCentre S) p q)
    (h : F ≫ contract (baseCentre S) = w ≫ q) : ∃ P, Through r w P F :=
  ⟨_,r.across.lift w F h.symm,r.across.lift_fst _ _ _,rfl,r.across.lift_snd _ _ _⟩

theorem Through.over (t : Through r w P F) :
    P ≫ J.blowupToBase = w ≫ p ∧ F ≫ contract (baseCentre S) = w ≫ q := by
  obtain ⟨l,rfl,rfl,rfl⟩ := t
  exact ⟨by rw [Category.assoc,← r.down.w,Category.assoc],
    by rw [Category.assoc,← r.across.w,Category.assoc]⟩

theorem Through.iff {Q : SpecOf A ⟶ J.blowup} (t : Through r w P F) (v : Through r w Q G) :
    P = Q ↔ F = G := by
  obtain ⟨l,b,rfl,rfl⟩ := t
  obtain ⟨k,c,rfl,rfl⟩ := v
  exact ⟨fun h => congrArg (· ≫ r.affine) (r.down.hom_ext (b.trans c.symm) h),
    fun h => congrArg (· ≫ r.ambient) (r.across.hom_ext (b.trans c.symm) h)⟩

theorem Through.change (t : Through r w P F) (σ : A →+* B) :
    Through r (ofRing σ ≫ w) (ofRing σ ≫ P) (ofRing σ ≫ F) := by
  obtain ⟨l,rfl,rfl,rfl⟩ := t
  exact ⟨ofRing σ ≫ l,Category.assoc ..,Category.assoc ..,Category.assoc ..⟩

end
end EPI.Incidence.Coble.RulingPoint
