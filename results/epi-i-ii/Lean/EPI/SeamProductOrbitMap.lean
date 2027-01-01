import EPI.SeamProductTransit

/-! Geometric change of scalars on primitive representatives agrees with the polynomial root map. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

variable {U V : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {a b c d u v x y : A}

def liftMap (σ : A →+* B) (w : Lift S) : Lift (MvPolynomial.map σ S) :=
  ⟨(σ w.1.1,σ w.1.2),w.2.1.map σ,by
    change atPair (σ _) (σ _) _ = _
    rw [← map_pair,w.2.2,map_zero]⟩

def orbitMap (σ : A →+* B) : Orbit S → Orbit (MvPolynomial.map σ S) :=
  Quotient.map (liftMap σ) (by
    rintro w z ⟨c,s,k,j⟩
    exact ⟨σ c,s.map _,(congrArg σ k).trans (map_mul σ _ _),(congrArg σ j).trans (map_mul σ _ _)⟩)

theorem orbitMap_apply (σ : A →+* B) (w : Lift S) :
    orbitMap σ (rayClass S w) = rayClass _ (liftMap σ w) := rfl

def rootMap (σ : A →+* B) (w : Root r) : Root (σ ∘ r) :=
  ⟨σ w.1,by rw [← nodes_map,eval_map,eval₂_at_apply,w.2,map_zero]⟩

variable (g : Tests U r S T)
variable (h : Tests (U.map σ) (σ ∘ r) (MvPolynomial.map σ S) (MvPolynomial.map σ T))

theorem ratio_map (w : Orbit S) :
    classify h (orbitMap σ w) = rootMap σ (classify g w) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep w
  rw [show Quotient.mk (orbit S) z = rayClass S z from rfl,orbitMap_apply,classify_iff]
  have f := congrArg σ ((classify_iff g z _).mp rfl)
  simp only [Matrix2.left,Matrix2.right,map_add,map_mul] at f
  exact f
end
end EPI.Incidence.Coble.BridgeProduct
