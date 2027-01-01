import EPIPaperIRulingBothOpen

/-! Pull back the center itself to a parameter chart, keeping both equations scheme-theoretically. -/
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

theorem reduce_plane (h : ρ (stepOnPlane K) = 0) :
    ∃ γ : Bin K →+* A, ProjectiveRows.closed γ = ρ := by
  refine ⟨ρ.comp (MvPolynomial.map PowerSeries.C),RingHom.ext fun z => ?_⟩
  have m : stepOnPlane K ∣ liftPlane (MvPolynomial.map PowerSeries.constantCoeff z) - z := by
    rw [stepOnPlane,parameter_iff,map_sub,SeamFlat.liftPlane_spec,sub_self]
  obtain ⟨w,j⟩ := m
  apply sub_eq_zero.mp
  change ρ (liftPlane (MvPolynomial.map PowerSeries.constantCoeff z)) - ρ z = _
  rw [← map_sub,j,map_mul,h,zero_mul]

theorem Span.centered (l : Span F p q O B₀) (o : w ≫ p = b) (d : J ≤ b.ker) :
    ∃ γ : Bin K →+* A, Centered F p q w (ProjectiveRows.closed γ) b := by
  obtain ⟨ρ,c⟩ := reverse (w ≫ q)
  rw [le_ker_iff_comap_eq_bot,← o,comap_comp,l.centre,← comap_comp,← c,← ModifiedCentre.centre_sum,
    comap_sup,ofRing,Hypersurface.pull,Hypersurface.pull,sup_eq_bot_iff,principal_bot,principal_bot] at d
  obtain ⟨γ,rfl⟩ := reduce_plane d.2
  exact ⟨γ,c.symm,o,d.1,d.2⟩

theorem Centered.scalar (c : Centered F p q w (ProjectiveRows.closed γ) b) :
    w ≫ q ≫ Copies.projection (PowerSeries K) (Plane K) =
      ofRing (γ.comp MvPolynomial.C) ≫ ofRing PowerSeries.constantCoeff := by
  rw [← Category.assoc,c.chart]
  change ofRing _ ≫ ofRing (MvPolynomial.C : PowerSeries K →+* Plane K) = _
  rw [compose,compose]
  exact congrArg ofRing (RingHom.ext fun t => closed_C γ t)

end
end EPI.Incidence.Coble.RulingPoint
