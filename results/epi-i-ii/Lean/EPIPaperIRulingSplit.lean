import EPIPaperIRulingRays

/-! Split both normal divisors by one functorial area criterion, without a reducedness hypothesis. -/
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

structure Rays {n : ℕ} (S : Expansion K m) (ρ : Plane K →+* A) (d : Fin n → A × A) : Prop where
  primitive : ∀ j, IsCoprime (d j).1 (d j).2
  solves : ∀ {R : Type u} [CommRing R] (σ : A →+* R) {u v : R} (j : Fin n),
    NewtonFrame.area (u,v) (Prod.map σ σ (d j)) = 0 → ModelPoint S (σ.comp ρ) u v
  selects : ∀ {R : Type u} [CommRing R] [IsLocalRing R] (σ : A →+* R) {u v : R},
    IsCoprime u v → ModelPoint S (σ.comp ρ) u v →
      ∃! j, NewtonFrame.area (u,v) (Prod.map σ σ (d j)) = 0

theorem fast_map (σ : A →+* B) (j : Fin 11) :
    Prod.map σ σ (fastRay e F E a b γ j) = fastRay e F E a b (σ.comp γ) j := by
  simp only [fastRay,direction,sectionRow,matrix,Matrix2.map,
    Prod.map_apply,RingHom.comp_apply,map_sub,map_mul,map_neg]

theorem slow_map (σ : A →+* B) (j : Fin 1) :
    Prod.map σ σ (slowRay e F E a b γ j) = slowRay e F E a b (σ.comp γ) j := by
  simp only [slowRay,pole,matrix,Matrix2.map,Prod.map_apply,RingHom.comp_apply,map_neg]

theorem fast_rays [CharZero K] (p : Active e F E a b γ) :
    Rays F (ProjectiveRows.closed γ) (fastRay e F E a b γ) := by
  refine ⟨fun _ => direction_coprime p.tests.det _,?_,?_⟩
  · intro R _ σ u v j h
    rw [fast_map] at h
    exact fast_of_area (p.map σ) h
  intro R _ _ σ u v h g
  simp only [fast_map]
  exact fast_area (p.map σ) h g

theorem slow_rays (p : Active e F E a b γ) :
    Rays E (ProjectiveRows.closed γ) (slowRay e F E a b γ) := by
  refine ⟨fun _ => pole_coprime p.tests.det,?_,?_⟩
  · intro R _ σ u v j h
    rw [slow_map] at h
    exact (slow_area (p.map σ) j).mpr h
  intro R _ _ σ u v _ g
  simp only [slow_map]
  exact ⟨0, (slow_area (p.map σ) 0).mp g,fun _ _ => Subsingleton.elim _ _⟩

end
end EPI.Incidence.Coble.RulingPoint
