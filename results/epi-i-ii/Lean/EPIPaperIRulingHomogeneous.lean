import EPIPaperIRulingAffine

/-! Compare the two homogeneous tests by the finite chart and its missing point. -/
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

variable {ρ₀ ρ₁ : Plane K →+* K} {T : Expansion K m} {a b : K}

theorem rescale {x y t : K} (u : t ≠ 0) :
    ModelPoint S ρ₀ (t*x) (t*y) ↔ ModelPoint S ρ₀ x y := by
  refine ⟨fun h => ?_,fun h => rescaled h t⟩
  simpa only [inv_mul_cancel_left₀ u] using rescaled h t⁻¹

theorem origin (h : 0 < m) : ModelPoint S ρ₀ 0 0 := by
  refine ⟨by rw [ReesChange.On,mul_zero,mul_zero],?_⟩
  unfold Vanishes
  have w := Bridge.pair_scale ((poly_hom S.layer).map ρ₀) (0 : K) (0 : K) (0 : K)
  simpa only [zero_mul,zero_pow h.ne'] using w

theorem finite {x y : K} (t : y ≠ 0) :
    ModelPoint S ρ₀ x y ↔ ModelPoint S ρ₀ (x/y) 1 := by
  rw [← rescale (t:=y⁻¹) (inv_ne_zero t),inv_mul_cancel₀ t,div_eq_mul_inv,mul_comm]

theorem infinity {x : K} (t : x ≠ 0) :
    ModelPoint S ρ₀ x 0 ↔ ModelPoint S ρ₀ 1 0 := by
  simpa only [mul_one,mul_zero] using (rescale (S:=S) (ρ₀:=ρ₀) (x:=1) (y:=0) t)

theorem homogeneous (h : 0 < m) (l : a ≠ 0)
    (e : ModelPoint T ρ₁ 1 0 ↔ ModelPoint S ρ₀ 1 0)
    (d : ∀ x, ModelPoint T ρ₁ (a*x+b) 1 ↔ ModelPoint S ρ₀ x 1)
    (x y : K) : ModelPoint T ρ₁ (a*x+b*y) y ↔ ModelPoint S ρ₀ x y := by
  by_cases t : y = 0
  · subst y
    rw [mul_zero,add_zero]
    by_cases w : x = 0
    · subst x
      rw [mul_zero]
      exact iff_of_true (origin h) (origin h)
    rw [infinity (mul_ne_zero l w),infinity w,e]
  rw [finite t,finite (S:=S) (x:=x) t,show (a*x + b*y)/y = a*(x/y)+b by
    rw [add_div,mul_div_assoc,mul_div_cancel_right₀ _ t],d]

end
end EPI.Incidence.Coble.RulingPoint
