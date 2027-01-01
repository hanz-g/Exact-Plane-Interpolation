import EPIPaperIRulingLocalFaces

/-! Lift normalized directions to genuine maps to the modification, compatibly with every base change. -/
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

variable {n N : ℕ} {d : Fin n → A × A} {v : A × A}
variable {O : J.blowup.IdealSheafData} {B₀ : U.IdealSheafData} {T : Expansion K N}
variable {b : SpecOf A ⟶ U} {Q : SpecOf A ⟶ J.blowup}
open EPI.Incidence.Coble.Hypersurface (principal)

def OnRay (r : Roof J (baseCentre S) p q) (C : Charts S) (w : SpecOf A ⟶ Y)
    (ρ : Plane K →+* A) (P : SpecOf A ⟶ J.blowup) (v : A × A) :=
  ∃ i x, Read r C w ρ P i x ∧ NewtonFrame.area (leftCoord i x,rightCoord i x) v = 0

theorem OnRay.change (l : OnRay r C w ρ P v) (σ : A →+* B) :
    OnRay r C (ofRing σ ≫ w) (σ.comp ρ) (ofRing σ ≫ P) (Prod.map σ σ v) := by
  obtain ⟨i,x,h,g⟩ := l
  refine ⟨i,σ x,h.change σ,?_⟩
  have t := area_map σ g
  cases i <;> simp only [leftCoord,rightCoord,Prod.map_apply,map_one] at t ⊢ <;> exact t

theorem OnRay.equal (a : Entire S) (l : OnRay r C w ρ P v) (k : IsCoprime v.1 v.2)
    (g : Read r C w ρ Q i x) :
    Q = P ↔ NewtonFrame.area (leftCoord i x,rightCoord i x) v = 0 := by
  obtain ⟨j,y,h,t⟩ := l
  rw [g.compare a h,← sub_eq_zero]
  exact ⟨fun m => area_chain (v:=(leftCoord j y,rightCoord j y)) (primitive_pair j y) m t,
    fun m => area_chain k m ((area_switch _ _).mp t)⟩

theorem lift_ray (r : Roof J (baseCentre S) p q) (C : Charts S) (a : Centered S p q w ρ b)
    (t : OnFace v) : ∃ P, OnRay r C w ρ P v := by
  obtain ⟨i,x,h⟩ := t
  obtain ⟨P,l⟩ := realize r C a.chart a.centre a.time i x
  exact ⟨P,i,x,l,h⟩

end
end EPI.Incidence.Coble.RulingPoint
