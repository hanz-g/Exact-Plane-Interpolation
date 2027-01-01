import EPIPaperITwoCurveDefect
import EPIPaperIExpectedFromResiduals

/-! I, Proposition 3.2, including the expected-dimension conclusion.
Upper estimates are sufficient for the residual dimensions. -/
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

theorem chart_exact (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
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
    (rs : (finrank K (sections v (T-slow)) : ℤ) ≤ max 0 (euler (T-slow))) :
    genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
    PrimeTest (ordersOf D) (D.1.toNat+1) := by
  have l : max (q*a) (p*c) ≤ max (q*a) (p*c) - 1 + 1 := by omega
  obtain ⟨lo,hi⟩ := chart_bound F S d v₀ X Y cop hq hp ha hc f s t ta tb hV hR
    ((max_le_iff.mp l).1) ((max_le_iff.mp l).2)
  exact upper_exact d ((Int.ofNat_le.mpr lo).trans (hi.trans (target_euler e hs hf rf rs)))

theorem chart_error (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v fast (fibre K x)) (Y : Actual v slow (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    [FiniteDimensional K (F.C.space (a-1))] [FiniteDimensional K (S.C.space (c-1))]
    (t : D - (a • fast + c • slow) = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    [FiniteDimensional K (S.C.space c)] (hV : (finrank K (S.C.space c) : ℤ) ≤ pair T slow-es)
    (hR : FastRank v T (fibre K x) (fibre K y) (F.image hq) (S.image hp) ef)
    (e : euler T - euler D = ef + es)
    (hs : pair T slow ≤ ef + es) (hf : ef + es ≤ pair T fast - 1)
    (rf : (finrank K (sections v (T-fast)) : ℤ) ≤ max 0 (euler (T-fast)))
    (rs : (finrank K (sections v (T-slow)) : ℤ) ≤ max 0 (euler (T-slow))) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤
      tri (D.1.toNat+1) - jetLength (ordersOf D) + (finrank K (F.C.space (a-1)) + finrank K (S.C.space (c-1))) := by
  have l : max (q*a) (p*c) ≤ max (q*a) (p*c) - 1 + 1 := by omega
  obtain ⟨lo,hi⟩ := chart_defect F S d v₀ X Y cop hq hp ha hc t ta tb hV hR
    ((max_le_iff.mp l).1) ((max_le_iff.mp l).2)
  apply euler_loss d
  rw [Nat.cast_add]
  exact (Int.ofNat_le.mpr lo).trans (hi.trans
    (add_le_add_left (target_euler e hs hf rf rs) _))

end
end EPI.Incidence.Coble.TwoWeights
