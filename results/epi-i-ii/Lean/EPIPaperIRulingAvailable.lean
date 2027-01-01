import EPIPaperIRulingRational

/-! The two local normal splittings on the same rational base neighborhood. -/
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

def Available (e : FieldOfDefinition →+* K) (π : U ⟶ SpecOf (PowerSeries K))
    (J B₀ D D' : U.IdealSheafData) (O : J.blowup.IdealSheafData) (x : U) :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ U) (q : Y ⟶ SpecOf (Plane K)) (F : Expansion K 11)
    (E : Expansion K 1) (bad : (Fin 2 → K) → Prop),
    x ∈ Set.range p ∧ p ≫ π = q ≫ Copies.projection (PowerSeries K) (Plane K) ∧
    Coupled p q J B₀ D D' O F E ∧ SplitSections.Basis e F E bad ∧
    ∀ (y : Y) (z : Fin 2 → K), p y = x → q y = chartPoint z → ¬ bad z

def Both (O I L : J.blowup.IdealSheafData) (e : FieldOfDefinition →+* K)
    (b : X ⟶ U) (φ : X ⟶ SpecOf K) : Prop :=
  (∃ f, Certified I (swiftTags J O I L e) b φ f) ∧
    ∃ s, Certified L (gentleTags K J) b φ s

theorem local_both [IsLocallyNoetherian U] [CharZero K] [IsAlgClosed K]
    (d : h₀ ≫ π = φ ≫ specialMap K) (c : J ≤ h₀.ker)
    (a : ∀ x, Available e π J B₀ D D' O x) :
    Near φ (fun _ i => Both O (residual J D) (residual J D') e (i ≫ h₀) (i ≫ φ)) := by
  intro x r
  obtain ⟨Y,p,q,F,E,bad,g,m,l,t,h⟩ := a ((x ≫ h₀) (fieldPoint K))
  have := l.span.left
  have j : (x ≫ h₀) (IsLocalRing.closedPoint K) ∈ Set.range p := by
    rw [show IsLocalRing.closedPoint K = fieldPoint K from Subsingleton.elim _ _]
    exact g
  obtain ⟨A,_,i,κ,w,o,k,s⟩ := neighborhood_over x h₀ p j
  obtain ⟨γ,y⟩ := l.span.centered s (c.trans (Scheme.Hom.le_ker_comp _ _))
  have u := y.over_field m d
  obtain ⟨z,v⟩ := rational_in u k r
  have n := h (w (ofRing κ (fieldPoint K))) z (by
    change (ofRing κ ≫ w ≫ p) (fieldPoint K) = _
    rw [s,← Category.assoc,k]) (y.read_point v)
  obtain ⟨R,H,σ,τ₀,a,b,u₀,r₀,f,b₁,b₂⟩ := both_open t l.same (γ:=γ) y.centre v n
  refine ⟨_,ofRing σ ≫ i,inferInstance,⟨ofRing τ₀,by rw [← Category.assoc,compose,r₀,k]⟩,?_⟩
  dsimp only
  rw [Category.assoc,Category.assoc,u,compose]
  exact l.families (y.change σ) f b₁ b₂

end
end EPI.Incidence.Coble.RulingPoint
