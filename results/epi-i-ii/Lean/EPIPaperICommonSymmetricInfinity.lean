import EPIPaperICommonSymmetricChartEquations
import EPICentralTopCoefficients

/-! Infinity requires only the two affine coordinates times the reciprocal scale to extend. Handle the constants and each monomial separately. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal FastCurve EPIOneMarkedRees EPI.PolynomialJet
open EPIShared.ActualAtSitesMatrix BiranII Bridge Smoothing Seam MarkedSlice
open CentralJets PlaneBlowup
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K} {D A : Div}
variable {m : ℕ} {R S : Type u} [CommRing R] [CommRing S]

open MvPolynomial

theorem regular_polynomial (φ : Bin K →+* S) (P : Subring S) {y : S}
    (t : y ∈ P) (k : ∀ r : K, φ (C r) ∈ P) (p : ∀ i, y * φ (X i) ∈ P)
    (g : Bin K) {n : ℕ} (e : g.totalDegree ≤ n) :
    y^n * φ g ∈ P := by
  rw [as_sum g,map_sum,Finset.mul_sum]
  refine P.sum_mem fun d hd => ?_
  let b := d.sum fun _ r => r
  have h : b ≤ n := (le_totalDegree hd).trans e
  have f : (∏ i ∈ d.support, (y * φ (X i)) ^ d i) =
      y^b * φ (d.prod fun i j => X i ^ j) := by
    simp only [mul_pow,Finset.prod_mul_distrib,← Finset.prod_pow_eq_pow_sum,
      Finsupp.prod,Finsupp.sum,map_prod,map_pow,b]
  rw [monomial_eq,map_mul,← Nat.sub_add_cancel h,pow_add]
  have l := P.mul_mem (P.pow_mem t (n-b)) (P.mul_mem (k (g.coeff d))
    (P.prod_mem (t:=d.support) (f:=fun i => (y * φ (X i))^d i)
      fun i _ => P.pow_mem (p i) _))
  rw [f] at l
  simpa only [mul_assoc,mul_left_comm,mul_comm] using l

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
