import EPIPaperIActualAdjacentThickenings
import EPIPaperIDefectBound

/-! Paper I, Lemma 3.1. Bound the codimension inside the actual restriction image. -/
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

theorem intersection_rank (D : Div) (w : ℕ) (U : Submodule K (Bin K)) :
    finrank K (imageAt e D w ⊓ U.comap (plane e D) : Submodule K _) =
      finrank K (residues D b w ⊓ U : Submodule K _) := by
  have g : Function.Injective (plane e D) :=
    (sections (centres b) D).subtype_injective.comp (planeEquiv e D).injective
  rw [← on_image e,Submodule.map_inf_eq_map_inf_comap]
  exact (Submodule.equivMapOfInjective _ g _).finrank_eq

def simultaneous (D T : Div) (x y : coeffRing K) (a c : ℕ) (hq : 0 < q) (hp : 0 < p) :=
  (tested D T (centres b) b x y a c hq hp).comap (plane e D)

theorem codimension (d : 0 ≤ D.1)
    (X : Actual (centres b) A (fibre K x)) (Y : Actual (centres b) B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) (wf : q*a ≤ w) (ws : p*c ≤ w) :
    finrank K (imageAt e D w) ≤
      finrank K (imageAt e D w ⊓ simultaneous e D T x y a c hq hp : Submodule K _) +
      deficit D b x y q p a c := by
  unfold simultaneous
  rw [image_rank,intersection_rank]
  exact exceptions d rfl X Y cop hq hp ha hc t wf ws

theorem joint_dimension (d : 0 ≤ D.1)
    (X : Actual (centres b) A (fibre K x)) (Y : Actual (centres b) B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (imageAt e D (w+1)) ∧
    finrank K (imageAt e D (w+1)) =
      finrank K (Global D b (w+1)) - finrank K (Global D b w) ∧
    finrank K (imageAt e D (w+1)) ≤
      finrank K (jointTests D T (centres b) b x y a c hq hp) + deficit D b x y q p a c := by
  obtain ⟨_,_,u,h,_⟩ := consecutive e D w
  refine ⟨h,u,?_⟩
  rw [image_rank,← increment_eq]
  exact (defect_bound d rfl X Y cop hq hp ha hc t wf ws).2

end
end EPI.Incidence.Coble.TwoWeights.Disk
