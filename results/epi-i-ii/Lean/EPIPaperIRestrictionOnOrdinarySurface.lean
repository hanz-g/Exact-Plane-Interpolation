import EPIPaperITwoCurveExpectedDimension
import EPIActualPolynomialPlaneOrdinaryJoint

/-! Transfer the linked bound to the H⁰ profile of the fixed ordinary
Rees surface. The field of the test configuration and the field of
the very general surface need not agree. -/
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


open Cusp
variable {T : Div} {ef es : ℤ}
variable (F : DivisorAtlas D b x y q p a c) (S : DivisorAtlas D b y x p q c a)

open EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
variable {k : Type*} [Field k] [CharZero k] {p₀ : Fin 10 → k × k} {r₀ : ℕ}

theorem chart_surface (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v fast (fibre K x)) (Y : Actual v slow (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (f : F.C.space (a-1) = ⊥) (s : S.C.space (c-1) = ⊥)
    (t : D - (a • fast + c • slow) = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    [FiniteDimensional K (S.C.space c)] (hV : (finrank K (S.C.space c) : ℤ) ≤ pair T slow-es)
    (hR : FastRank v T (fibre K x) (fibre K y) (F.image hq) (S.image hp) ef)
    (e : euler T - euler D = ef + es)
    (hs : pair T slow ≤ ef + es) (hf : ef + es ≤ pair T fast - 1)
    (rf : (finrank K (sections v (T-fast)) : ℤ) ≤ max 0 (euler (T-fast)))
    (rs : (finrank K (sections v (T-slow)) : ℤ) ≤ max 0 (euler (T-slow)))
    (profile : OrdinaryTenProfile k p₀ D.1.toNat (ordersOf D) r₀) :
    r₀ = (D.1.toNat+2).choose 2 - jetLength (ordersOf D) ∧
    ((D.1.toNat+2).choose 2 = jetLength (ordersOf D) →
      ∃ e : Lower k (D.1.toNat+1) ≃ₗ[k] Targets k (ordersOf D),
        e.toLinearMap = atSites (ordersOf D) p₀ (D.1.toNat+1)) := by
  have h := chart_exact F S d v₀ X Y cop hq hp ha hc f s t ta tb hV hR e hs hf rf rs
  exact profile.2.1 ((genericExact_iff_primeTest _ _).mpr h.2)

end
end EPI.Incidence.Coble.TwoWeights
