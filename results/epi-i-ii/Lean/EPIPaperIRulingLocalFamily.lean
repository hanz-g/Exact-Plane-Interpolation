import EPIPaperIRulingOnRay

/-! On a single neighborhood these sections classify all local-ring lifts to the strict transform. -/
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

structure Sections {X : Scheme.{u}} (J : U.IdealSheafData) (I : J.blowup.IdealSheafData)
    (b : X ⟶ U) (f : Fin n → (X ⟶ J.blowup)) : Prop where
  above : ∀ j, f j ≫ J.blowupToBase = b
  inside : ∀ j, I ≤ (f j).ker
  fibers : ∀ {R : Type u} [CommRing R] [IsLocalRing R] (y : SpecOf R ⟶ X)
    (z : SpecOf R ⟶ J.blowup), z ≫ J.blowupToBase = y ≫ b →
      I ≤ z.ker → ∃! j, z = y ≫ f j

theorem Sections.local_family [IsLocallyNoetherian U]
    (l : Span S p q O B₀) (c : Centered S p q w ρ b)
    (h : T.base = S.base) (a : Entire T) (u : D.comap p = (principal (whole T)).comap q)
    (d₀ : Rays T ρ d) {f : Fin n → (SpecOf A ⟶ J.blowup)}
    (m : ∀ j, OnRay r C w ρ (f j) (d j)) : Sections J (residual J D) b f := by
  have := l.left
  have := l.right
  constructor
  · intro j
    obtain ⟨i,x,t,_⟩ := m j
    exact t.base.1.trans c.point
  · intro j
    obtain ⟨i,x,t,k⟩ := m j
    exact (t.shared h a l.centre u).mpr (d₀.solves (RingHom.id A) j k)
  intro R _ _ y z e v
  obtain ⟨σ,rfl⟩ := reverse y
  rw [← c.point,← Category.assoc] at e
  have p₀ : (ofRing σ ≫ w) ≫ q = ofRing (σ.comp ρ) := by rw [Category.assoc,c.chart,compose]
  obtain ⟨i,x,t⟩ := covers_lifts r C p₀ e
  have g := d₀.selects σ (primitive_pair i x) ((t.shared h a l.centre u).mp v)
  have eq (j : Fin n) := ((m j).change σ).equal l.entire ((d₀.primitive j).map σ) t
  exact (existsUnique_congr eq).mpr g

end
end EPI.Incidence.Coble.RulingPoint
