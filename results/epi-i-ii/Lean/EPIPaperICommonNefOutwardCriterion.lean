import EPIPaperICommonNefAgainstAll

/-! I, Proposition 9.2, first assertion in the standard marked surface model. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

open scoped Classical
variable [X.IsProjectiveOver K] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    (P : Marks ι X) {I : X.IdealSheafData}


variable {K P}

theorem outward_product (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) (t : ℕ) :
    (t:ℝ)+1 ≤ ∑ i, w i*outward w t i := by
    calc
      _ = ∑ i, ((t:ℝ)+1)*w i^2 := by rw [← Finset.mul_sum,s,mul_one]
      _ ≤ _ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [pow_two,← mul_assoc,mul_comm _ (w i)]
        exact mul_le_mul_of_nonneg_left (outward_near u s t i).1 (u i)

theorem Nef.every (v : Nef K P w) (h : Standard K P)
    (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) (t : ℕ) :
    betti K (system P t (outward w t)) 0 = 0 := by
  by_contra! e
  have a := v.positive h (Nat.pos_of_ne_zero e)
  have q := outward_product u s t
  linarith

theorem Standard.criterion (h : Standard K P)
    (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) :
    Nef K P w ↔ EmptyTests K P w :=
  ⟨fun v M => ⟨M, le_rfl,v.every h u s M⟩,h.positive u s⟩

theorem Standard.all_tests (h : Standard K P)
    (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) :
    Nef K P w ↔ ∀ t, betti K (system P t (outward w t)) 0 = 0 :=
  ⟨fun v => v.every h u s,fun v => h.positive u s fun M => ⟨M,le_rfl,v M⟩⟩

end
end EPI.Incidence.Coble.GeometricNef
