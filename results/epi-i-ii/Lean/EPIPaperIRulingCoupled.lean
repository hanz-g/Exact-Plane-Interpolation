import EPIPaperIRulingLocalFamily

/-! Simultaneous marked chart hypotheses and the intrinsic identity of each lifted section. -/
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

structure Coupled (p : Y ⟶ U) (q : Y ⟶ SpecOf (Plane K)) (J B₀ D D' : U.IdealSheafData)
    (O : J.blowup.IdealSheafData) (F : Expansion K 11) (E : Expansion K 1) : Prop where
  span : Span F p q O B₀
  fast : D.comap p = (principal (whole F)).comap q
  slow : D'.comap p = (principal (whole E)).comap q
  entire : Entire E
  same : E.base = F.base

theorem Centered.change (c : Centered S p q w ρ b) (σ : A →+* B) :
    Centered S p q (ofRing σ ≫ w) (σ.comp ρ) (ofRing σ ≫ b) := by
  exact ⟨by rw [Category.assoc,c.chart,compose],by rw [Category.assoc,c.point],
    by rw [RingHom.comp_apply,c.centre,map_zero],by rw [RingHom.comp_apply,c.time,map_zero]⟩

theorem OnRay.mark [IsLocallyNoetherian U] [CharZero K]
    (l : Coupled p q J B₀ D D' O F E)
    (c : Centered F p q w₀ (ProjectiveRows.closed δ) k)
    (a : Active e F E u v δ) (h : ∀ t, δ (MvPolynomial.C t) = t) {j : Fin 11}
    (s : OnRay r₀ C₀ w₀ (ProjectiveRows.closed δ) z (fastRay e F E u v δ j)) :
    Mark J O (residual J D) (residual J D') e k z j := by
  have := l.span.left
  obtain ⟨M,t⟩ := axes r₀ C₀ l.span.entire l.span.centre l.span.parameter l.span.total
    c.chart c.point c.centre c.time
  obtain ⟨i,x,r,g⟩ := s
  exact (r.mark l.span c t l.fast l.slow l.entire l.same j).mpr ((ray_tag a h _ _ _).mpr g)

end
end EPI.Incidence.Coble.RulingPoint
