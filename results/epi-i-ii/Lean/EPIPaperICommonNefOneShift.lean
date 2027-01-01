import EPIPaperICommonNefOutward

/-! A single plane shift for every outward rounding in every direction. -/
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


theorem expected_raised (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) {c : ℕ}
    (q : 5*(∑ i, w i) ≤ 2*c + 3)
    (r : 6*(Fintype.card ι:ℝ) ≤ (c:ℝ)*(c+3)) (t : ℕ) :
    0 < expected (t+c) (outward w t) := by
  have k := expected_real (t+c) (outward w t)
  rw [Nat.cast_add] at k
  have h : (1:ℝ) ≤ expected (t+c) (outward w t) := by
    linarith [expected_low u s t, expected_real t (outward w t),
      mul_le_mul_of_nonneg_right q (Nat.cast_nonneg t)]
  exact_mod_cast zero_lt_one.trans_le h

theorem positive_shift (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) (t : ℕ) :
    0 < expected (t+3*Fintype.card ι) (outward w t) := by
  apply expected_raised u s
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => unit_le_one s i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
  · push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]

end
end EPI.Incidence.Coble.GeometricNef
