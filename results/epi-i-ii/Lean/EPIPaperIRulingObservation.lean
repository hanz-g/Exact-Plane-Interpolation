import EPIPaperIRulingLabels

/-! Produce a simultaneous coordinate observation directly from each marked blowup chart. -/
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

open EPI.Incidence.Coble.Hypersurface (principal)
variable {w₀ : SpecOf K ⟶ Y} {B₀ : U.IdealSheafData}

structure Span (S : Expansion K m) (p : Y ⟶ U) (q : Y ⟶ SpecOf (Plane K))
    (O : J.blowup.IdealSheafData) (B₀ : U.IdealSheafData) : Prop where
  left : IsOpenImmersion p
  right : IsOpenImmersion q
  entire : Entire S
  centre : J.comap p = (sheaf (baseCentre S)).comap q
  parameter : B₀.comap p = (principal (stepOnPlane K)).comap q
  total : O * ModifiedChart.exceptional J = B₀.comap J.blowupToBase

structure Centered (S : Expansion K m) (p : Y ⟶ U) (q : Y ⟶ SpecOf (Plane K))
    (w : SpecOf A ⟶ Y) (ρ : Plane K →+* A) (k : SpecOf A ⟶ U) : Prop where
  chart : w ≫ q = ofRing ρ
  point : w ≫ p = k
  centre : ρ S.base = 0
  time : ρ (stepOnPlane K) = 0

variable {T : Expansion K 1}

theorem observes [IsLocallyNoetherian U] {n : ℕ} {T : Expansion K n}
    (l : Span S p q O B₀) (j : Centered S p q w₀ ξ k)
    (m : Describes r C w₀ ξ M)
    (b : T.base = S.base) (a : Entire T) (v : D.comap p = (principal (whole T)).comap q) :
    Presents M (residual J D) T ξ := by
  have := l.left
  have := l.right
  constructor
  · constructor
    · rintro ⟨z,h,o,u⟩
      obtain ⟨i,x,hx⟩ := covers_lifts r C j.chart (h.trans j.point.symm)
      have e := (hx.old l.entire l.centre l.parameter l.total).mp o
      have t := (hx.shared b a l.centre v).mp u
      rw [e] at t
      cases i
      · exact t
      exact (one_ne_zero e).elim
    intro u
    obtain ⟨z,h⟩ := realize r C j.chart j.centre j.time .old 0
    exact ⟨z,h.base.1.trans j.point,(h.old l.entire l.centre l.parameter l.total).mpr rfl,
      (h.shared b a l.centre v).mpr u⟩
  intro x
  exact (m (RingHom.id K) x).shared b a l.centre v

end
end EPI.Incidence.Coble.RulingPoint
