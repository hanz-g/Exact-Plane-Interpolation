import EPI.SeamSplitPoints

/-! Exact factorization persists after arbitrary base change, including into nonreduced algebras. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

variable {U : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}

theorem binary_map (r : Fin 11 → A) (σ : A →+* B) :
    MvPolynomial.map σ (binary r) = binary (σ ∘ r) := by
  simp only [binary,map_prod,map_sub,map_X,map_mul,map_C,Function.comp_apply]

theorem pole_map (U : Matrix2 A) (S : Bin A) (σ : A →+* B) :
    σ (atPole U S) = atPole (U.map σ) (MvPolynomial.map σ S) := by
  rw [atPole,map_pair,map_neg]
  rfl

theorem zero_map (U : Matrix2 A) (S : Bin A) (σ : A →+* B) :
    σ (atZero U S) = atZero (U.map σ) (MvPolynomial.map σ S) := by
  rw [atZero,map_pair,map_neg]
  rfl

theorem Separates.map (t : Separates U r S T) (σ : A →+* B) :
    Separates (U.map σ) (σ ∘ r) (MvPolynomial.map σ S) (MvPolynomial.map σ T) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Matrix2.map_det]
    exact t.frame.map _
  · rw [← pole_map]
    exact t.pole_unit.map _
  · rw [← zero_map]
    exact t.zero_unit.map _
  · rw [← inverse_map,t.fast,map_mul,map_C,binary_map,pole_map]
  rw [← inverse_map,t.slow,map_mul,map_C,map_X,zero_map]
end
end EPI.Incidence.Coble.SplitSections
