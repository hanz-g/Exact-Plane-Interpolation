import EPIDiskCommonResidual

/-! Paper I, Lemma 3.1. All conclusions for the same disk and all positive division orders. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

structure SectionBounds (b : Ten → PowerSeries K × PowerSeries K) (A B : Div)
    (x y : coeffRing K) (hq : 0 < q) (hp : 0 < p) : Prop where
  all : ∃ e : Function.Injective (centres b), ∀ (D T : Div) (a c N : ℕ), 0 ≤ D.1 → 0 < a → 0 < c →
    D - (a • A + c • B) = T → q*a ≤ N → p*c ≤ N →
    let U := imageAt e D N
    let L := simultaneous e D T x y a c hq hp
    let δ := deficit D b x y q p a c
    genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K U ∧
    finrank K U = finrank K (Global D b N) - finrank K (Global D b (N-1)) ∧
    finrank K U ≤ finrank K (U ⊓ L : Submodule K _) + δ ∧
    finrank K U ≤ finrank K (jointTests D T (centres b) b x y a c hq hp) + δ ∧
    (δ = 0 → ∀ g ∈ U,
      ∃! u : Γ(strict (centres b) T,⊤),
        plane e D g = (fibre K x)^a * (fibre K y)^c * plane e T u ∧
        planeEquiv e T u ∈ jointTests D T (centres b) b x y a c hq hp)

include e in
theorem section_bounds
    (X : Actual (centres b) A (fibre K x)) (Y : Actual (centres b) B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) : SectionBounds b A B x y hq hp := by
  refine ⟨e,fun D T a c N d ha hc t wf ws => ?_⟩
  have pN := (Nat.mul_pos hq ha).trans_le wf
  have sN : N-1+1 = N := Nat.sub_add_cancel pN
  have r := joint_dimension (w:=N-1) e d X Y cop hq hp ha hc t
    (by rw [sN];exact wf) (by rw [sN];exact ws)
  rw [sN] at r
  exact ⟨r.1,r.2.1,codimension e d X Y cop hq hp ha hc t wf ws,r.2.2,
    common e d X Y cop hq hp ha hc t wf ws⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
