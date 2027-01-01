import EPIPaperIRulingObservation

/-! Simultaneous normal coordinates on the actual pair of strict transforms and the ambient exceptional fibre. -/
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

variable {w₀ : SpecOf K ⟶ Y} {B₀ : U.IdealSheafData}
open EPI.Incidence.Coble.Hypersurface (principal)

theorem Span.coordinates (l : Span S p q O B₀)
    {b : SpecOf A ⟶ U} (j : Centered S p q w ρ b) :
    ∃ (r : Roof J (baseCentre S) p q) (C : Charts S) (n : Axis J O b),
      Describes r C w ρ n := by
  have := l.left
  have := l.right
  obtain ⟨d⟩ := roof _ _ l.centre
  let c : Charts S := fun i => Classical.choice (ModifiedChart.square l.entire i)
  exact ⟨d,c,axes d c l.entire l.centre l.parameter l.total j.chart j.point j.centre j.time⟩

theorem simultaneous [IsLocallyNoetherian U] {D' : U.IdealSheafData}
    (l : Span F p q O B₀) (j : Centered F p q w₀ ξ k)
    (u : D.comap p = (principal (whole F)).comap q)
    (g : D'.comap p = (principal (whole E)).comap q) (a : Entire E) (h : E.base = F.base) :
    ∃ M : Axis J O k, Presents M (residual J D) F ξ ∧ Presents M (residual J D') E ξ := by
  obtain ⟨r,C,n,m⟩ := l.coordinates j
  exact ⟨n,observes l j m rfl l.entire u,observes l j m h a g⟩

theorem peak_unique (l : Span S p q O B₀) (j : Centered S p q w₀ ξ k) :
    ∃! z : SpecOf K ⟶ J.blowup, z ≫ J.blowupToBase = k ∧ O ≤ z.ker := by
  have := l.left
  obtain ⟨r,C,_,_⟩ := l.coordinates j
  obtain ⟨z,h⟩ := realize r C j.chart j.centre j.time .old 0
  refine ⟨z,⟨h.base.1.trans j.point,(h.old l.entire l.centre l.parameter l.total).mpr rfl⟩,?_⟩
  rintro z' ⟨b,y⟩
  obtain ⟨i,x,s⟩ := covers_lifts r C j.chart (b.trans j.point.symm)
  apply (s.compare l.entire h).mpr
  rw [(s.old l.entire l.centre l.parameter l.total).mp y]
  simp only [rightCoord,mul_zero,zero_mul]

end
end EPI.Incidence.Coble.RulingPoint
