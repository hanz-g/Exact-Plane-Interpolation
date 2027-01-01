import EPIPaperIRulingAvailable

/-! Global splitting of the two exceptional parts from admissible paired charts. -/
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

variable {π : U ⟶ SpecOf (PowerSeries K)}

theorem global_both [CharZero K] [IsAlgClosed K] [IsLocallyNoetherian U]
    [AlgebraicGeometry.IsReduced X] [LocallyOfFiniteType φ] [IsSeparated J.blowupToBase]
    (d : h₀ ≫ π = φ ≫ specialMap K) (c : J ≤ h₀.ker)
    (a : ∀ x, Available e π J B₀ D D' O x) :
    Both O (residual J D) (residual J D') e h₀ φ := by
  obtain ⟨V,g⟩ := (local_both d c a).cover
  constructor
  · exact Certified.glue (t:=swiftTags _ _ _ _ e) (swift_unambiguous e) V (fun i => (g i).1)
  exact Certified.glue (t:=gentleTags K J) gentle_unambiguous V (fun i => (g i).2)

theorem Both.copies [IsClosedImmersion h₀] [IsSeparated J.blowupToBase]
    (a : Both O I L e h₀ φ) (c : h₀.ker = J) :
    (∃ f : Repeat X 11 ≅ (I ⊔ ModifiedChart.exceptional J).subscheme,
      f.hom ≫ (I ⊔ ModifiedChart.exceptional J).subschemeι ≫ J.blowupToBase =
        bundle (fun _ : Fin 11 => h₀)) ∧
    (∃ g : Repeat X 1 ≅ (L ⊔ ModifiedChart.exceptional J).subscheme,
      g.hom ≫ (L ⊔ ModifiedChart.exceptional J).subschemeι ≫ J.blowupToBase =
        bundle (fun _ : Fin 1 => h₀)) := by
  obtain ⟨⟨_,f⟩,⟨_,g⟩⟩ := a
  exact ⟨⟨f.copies c,f.copies_above c⟩,⟨g.copies c,g.copies_above c⟩⟩

end
end EPI.Incidence.Coble.RulingPoint
