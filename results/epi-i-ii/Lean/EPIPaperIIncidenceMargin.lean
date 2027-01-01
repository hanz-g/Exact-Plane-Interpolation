import EPIPaperISlowLossCancellation
import EPIPaperIRestrictionOnOrdinarySurface

/-! The slow top image need not be constructed or estimated separately.
Express the two inequalities entirely in terms of the full slow space
and the remaining dimensions in the two preceding degrees. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp
variable {T B : Div} {j : ℤ}


variable {W : Variables → PowerSeries K} (Z : TwoCharts v W q p)
open EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems

theorem TwoCharts.margin (ha : 0 < a) (hc : 0 < c)
    (t : remainder D a c = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    (r : FastRank v T (fibre K (fastOf W)) (fibre K (slowOf W))
      (Z.U.image D (slowOf W) p a c) (Z.V.image D (fastOf W) q c a) j)
    (lf : (finrank K (sections v (T-fast)) : ℤ) +
        finrank K (Z.U.cut D (slowOf W) p a c (a-1)) +
        finrank K (Z.V.cut D (fastOf W) q c a (c-1)) ≤ max 0 (euler D))
    (ls : (finrank K (sections v (T-slow)) : ℤ) +
        finrank K (Z.U.cut D (slowOf W) p a c (a-1)) +
        finrank K (Z.V.cut D (fastOf W) q c a c) ≤ max 0 (euler D) + j) :
    Z.nullity D a c ≤ (euler D).toNat := by
  have h := slow_cancellation Z.U Z.V Z.regular ha hc ta tb r
  rw [TwoCharts.nullity,t]
  omega

theorem TwoCharts.allowance (ha : 0 < a) (hc : 0 < c)
    (t : remainder D a c = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    (r : FastRank v T (fibre K (fastOf W)) (fibre K (slowOf W))
      (Z.U.image D (slowOf W) p a c) (Z.V.image D (fastOf W) q c a) j)
    (rf : (finrank K (sections v (T-fast)) : ℤ) ≤ max 0 (euler (T-fast)))
    (rs : (finrank K (sections v (T-slow)) : ℤ) ≤ max 0 (euler (T-slow)))
    (df : (finrank K (Z.U.cut D (slowOf W) p a c (a-1)) : ℤ) +
        finrank K (Z.V.cut D (fastOf W) q c a (c-1)) ≤
        max 0 (euler D) - max 0 (euler (T-fast)))
    (ds : (finrank K (Z.U.cut D (slowOf W) p a c (a-1)) : ℤ) +
        finrank K (Z.V.cut D (fastOf W) q c a c) ≤
        max 0 (euler D) - max 0 (euler (T-slow)) + j) :
    Z.nullity D a c ≤ (euler D).toNat :=
  Z.margin ha hc t ta tb r (by omega) (by omega)

theorem TwoCharts.surface [Infinite K]
    {k : Type*} [Field k] [CharZero k] {p₀ : Fin 10 → k × k} {r₀ : ℕ}
    (hq : 0 < q) (hp : 0 < p) (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c)
    (h : Z.nullity D a c ≤ (euler D).toNat)
    (profile : OrdinaryTenProfile k p₀ D.1.toNat (ordersOf D) r₀) :
    r₀ = (D.1.toNat+2).choose 2 - jetLength (ordersOf D) ∧
    ((D.1.toNat+2).choose 2 = jetLength (ordersOf D) →
      ∃ e : Lower k (D.1.toNat+1) ≃ₗ[k] Targets k (ordersOf D),
        e.toLinearMap = atSites (ordersOf D) p₀ (D.1.toNat+1)) := by
  have u := (Z.test hq hp d ha hc).2 h
  exact profile.2.1 ((genericExact_iff_primeTest _ _).mpr u.2)

end
end EPI.Incidence.Coble.TwoWeights
