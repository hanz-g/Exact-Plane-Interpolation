import EPIPaperIRulingArea

/-! Choose one principal neighborhood for the entire set of projective directions. -/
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

open EPI.Incidence.Coble.Moments
open EPI.PolynomialJet Bridge
variable {e : FieldOfDefinition →+* K} {F : Expansion K 11} {E : Expansion K 1}
variable {a b : K} {γ : Bin K →+* A}

variable {n : ℕ} {d : Fin n → A × A}


theorem pivot (k : A →+* K) {v : A × A} (p : IsCoprime v.1 v.2) :
    ∃ c : A, k c ≠ 0 ∧ ∀ {R : Type u} [CommRing R] (σ : A →+* R), IsUnit (σ c) →
      OnFace (Prod.map σ σ v) := by
  by_cases h : k v.1 = 0
  · have t : k v.2 ≠ 0 := by
      intro j
      obtain ⟨x,y,a⟩ := p.map k
      rw [h,j,mul_zero,mul_zero,add_zero] at a
      exact zero_ne_one a
    exact ⟨v.2,t,fun σ u => on_face (.inr u)⟩
  exact ⟨v.1,h,fun σ u => on_face (.inl u)⟩

theorem Rays.neighborhood (l : Rays S ρ d) (k : A →+* K) :
    ∃ c : A, k c ≠ 0 ∧ ∀ {R : Type u} [CommRing R] (σ : A →+* R), IsUnit (σ c) →
      ∀ j, OnFace (Prod.map σ σ (d j)) := by
  choose c n h using fun j => pivot k (l.primitive j)
  refine ⟨∏ j, c j,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => n i)
  intro R _ σ t j
  rw [map_prod] at t
  exact h j σ (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun i => σ (c i)) (Finset.mem_univ j)) t)

theorem Rays.map (l : Rays S ρ d) (σ : A →+* B) :
    Rays S (σ.comp ρ) (fun j => Prod.map σ σ (d j)) := by
  refine ⟨fun j => (l.primitive j).map σ,?_,?_⟩
  · intro R _ τ u v j h
    exact l.solves (τ.comp σ) j h
  intro R _ _ τ u v h g
  exact l.selects (τ.comp σ) h g

end
end EPI.Incidence.Coble.RulingPoint
