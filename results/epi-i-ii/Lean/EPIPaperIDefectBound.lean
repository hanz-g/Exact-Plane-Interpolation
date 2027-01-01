import EPIPaperIExceptionalCodimension

/-! The two-kernel comparison with neither predecessor required to
vanish. Measured defects are carried all the way to the residual
rank estimate. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals
open LinearMap
variable {A B : Div}

variable {T : Div} {ef es ts : ℤ}

theorem defect_bound (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
    increment D b w ≤ finrank K (jointTests D T v b x y a c hq hp) +
      deficit D b x y q p a c := by
  rw [increment_eq]
  have h := exceptions d v₀ X Y cop hq hp ha hc t wf ws
  have k : FiniteDimensional K (tested D T v b x y a c hq hp) := by
    unfold tested
    infer_instance
  refine ⟨lower_approx _ _ _,h.trans (Nat.add_le_add_right ?_ _)⟩
  exact (Submodule.finrank_mono inf_le_right).trans (Submodule.finrank_map_le _ _)

theorem defect_rows (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (q p a c : ℕ) :
    deficit D b x y q p a c =
      (finrank K (testRows D b x y q p a c (q*a-1)) - finrank K (highRows D b x q (q*a-1))) +
      (finrank K (testRows D b y x p q c a (p*c-1)) - finrank K (highRows D b y p (p*c-1))) := by
  rw [← symbol_nullities,← symbol_nullities,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rfl

theorem defect_rank (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) (ta : A.1 ≤ T.1) (tb : B.1 ≤ T.1)
    (hV : (finrank K (topImages D b y x q c a hp) : ℤ) ≤ ts-es)
    (hR : FastRank v T (fibre K x) (fibre K y)
      (topImages D b x y p a c hq) (topImages D b y x q c a hp) ef)
    (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
    (increment D b w : ℤ) ≤
      (max (finrank K (sections v (T-A)) : ℤ)
        ((finrank K (sections v (T-B)) : ℤ) + ts - (ef+es))) +
      deficit D b x y q p a c := by
  obtain ⟨l,u⟩ := defect_bound d v₀ X Y cop hq hp ha hc t wf ws
  have := top_finite D b Y.nz cop.symm q c a hp
  refine ⟨l,(Int.ofNat_le.mpr u).trans ?_⟩
  rw [Nat.cast_add]
  exact add_le_add_left (residual_rank X Y ta tb _ _ hV hR) _

end
end EPI.Incidence.Coble.TwoWeights
