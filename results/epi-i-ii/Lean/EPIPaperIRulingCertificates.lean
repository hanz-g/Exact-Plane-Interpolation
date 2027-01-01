import EPIPaperIRulingCoupled

/-! On a normalized affine open both splittings have compatible labels for descent. -/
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

variable {n : ℕ} {X : Scheme.{u}}

abbrev Tags (K : Type u) [Field K] (J : U.IdealSheafData) (n : ℕ) :=
  Fin n → (SpecOf K ⟶ U) → (SpecOf K ⟶ J.blowup) → Prop

def swiftTags (J : U.IdealSheafData) (O I L : J.blowup.IdealSheafData)
    (e : FieldOfDefinition →+* K) : Tags K J 11 := fun j k z => Mark J O I L e k z j

def gentleTags (K : Type u) [Field K] (J : U.IdealSheafData) : Tags K J 1 :=
  fun _ _ _ => True

structure Certified (I : J.blowup.IdealSheafData) (t : Tags K J n) (b : X ⟶ U)
    (φ : X ⟶ SpecOf K) (f : Fin n → (X ⟶ J.blowup)) : Prop extends Sections J I b f where
  label : ∀ y : SpecOf K ⟶ X, y ≫ φ = 𝟙 _ → ∀ j, t j (y ≫ b) (y ≫ f j)

theorem Coupled.families [IsLocallyNoetherian U] [CharZero K]
    (l : Coupled p q J B₀ D D' O F E)
    (c : Centered F p q w (ProjectiveRows.closed γ) b) (a : Active e F E u v γ)
    (h : ∀ j, OnFace (fastRay e F E u v γ j)) (g : ∀ j, OnFace (slowRay e F E u v γ j)) :
    let φ := ofRing (γ.comp MvPolynomial.C)
    (∃ f, Certified (residual J D) (swiftTags J O (residual J D) (residual J D') e) b φ f) ∧
      ∃ s, Certified (residual J D') (gentleTags K J) b φ s := by
  obtain ⟨r,C,_,_⟩ := l.span.coordinates c
  constructor
  · choose f w₁ using fun j => lift_ray r C c (h j)
    refine ⟨f,Sections.local_family l.span c rfl l.span.entire l.fast (fast_rays a) w₁,?_⟩
    intro y d j
    obtain ⟨σ,rfl⟩ := reverse y
    have m := (w₁ j).change σ
    rw [fast_map] at m
    refine OnRay.mark l (c.change σ) (a.map σ) ?_ m
    intro t
    have e₀ : σ.comp (γ.comp (MvPolynomial.C : K →+* Bin K)) = RingHom.id K := by
      apply faithful
      rw [← compose,d]
      exact (Spec.map_id _).symm
    exact DFunLike.congr_fun e₀ t
  choose s w₂ using fun j => lift_ray r C c (g j)
  exact ⟨s,Sections.local_family l.span c l.same l.entire l.slow (slow_rays a) w₂,
    fun _ _ _ => trivial⟩

end
end EPI.Incidence.Coble.RulingPoint
