import EPIPaperISexticOriginalCobleDVRSecondActualWConormalRatioTransition

/-! Compute the Euler row compatibility on the *one common actual
native τ chart*, rather than the different g and ĝ denominator charts.
The finite and reciprocal row pairs agree up to the true reduced y².
This is the ratio input for the true projective point comparison. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open BiranII
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s z : actualReesIndex I)
private abbrev B := nativeExceptionalChartRing I t
private abbrev q := nativeExceptionalChartQuotient I t
private abbrev b := (nativeExceptionalChartBase I t).comp (Ideal.Quotient.mk I)
private abbrev w (s : actualReesIndex I) := q I t (reesChartRatio I t s)

theorem nativeExceptional_tau_normalized_ratio (a c : A)
    (h : z.val-(a*s.val-c*t.val)∈I^2) :
    w I t z=b I t a*w I t s-b I t c := by
  have h' : z.val-(a*s.val+(-c)*t.val)∈I^2 := by
    simpa only [neg_mul,sub_eq_add_neg] using h
  have H := nativeExceptional_ratio_changes_by_conormal_affine_transition I t s z a (-c) h'
  change w I t z=b I t a*w I t s+b I t (-c) at H
  exact H.trans (by rw [map_neg,← sub_eq_add_neg])

theorem nativeExceptional_tau_Euler_rows_common_scale (x y : A)
    (hxy : Ideal.Quotient.mk I x*Ideal.Quotient.mk I y=1)
    (h : z.val-y^2*(t.val+y^2*s.val)∈I^2) :
    b I t x ^ 2*w I t z-1=b I t y ^ 2*w I t s ∧
    w I t z=b I t y ^ 2*(1+b I t y ^ 2*w I t s) ∧
    IsUnit (b I t y ^ 2) := by
  have h' : z.val-(y^4*s.val+y^2*t.val)∈I^2 :=
    (congrArg (fun a : A => z.val-a∈I^2) (show y^2*(t.val+y^2*s.val)=
      y^4*s.val+y^2*t.val by ring)).mp h
  have hh := nativeExceptional_ratio_changes_by_conormal_affine_transition I t s z (y^4) (y^2) h'
  change w I t z=b I t (y^4)*w I t s+b I t (y^2) at hh
  rw [map_pow,map_pow] at hh
  have h₀ : b I t x*b I t y=1 := by
    let f := nativeExceptionalChartBase I t
    exact ((map_mul f _ _).symm.trans (congrArg f hxy)).trans (map_one f)
  have hu : IsUnit (b I t y) := isUnit_iff_exists_inv.mpr ⟨b I t x,(mul_comm _ _).trans h₀⟩
  have h₂ : b I t x ^ 2*b I t y ^ 2=1 := by
    rw [← mul_pow,h₀,one_pow]
  refine ⟨?_,?_,hu.pow 2⟩
  · rw [hh]
    calc
      _ = (b I t x ^ 2*b I t y ^ 2)*(b I t y ^ 2*w I t s+1)-1 := by ring
      _ = _ := by rw [h₂,one_mul,add_sub_cancel_right]
  · rw [hh]
    ring

end EPIPaperI.CobleSecondBlowupChart
