import EPIPaperIChartSectionInjection
import EPIPaperITwoCurveRestriction
import EPIPaperIDefectBound

/-! I, Lemma 3.1 and Proposition 3.2 with a dimension loss.
The loss is at most the sum of the two predecessor dimensions.
The same arc suffices on both sides. -/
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


variable {A B T : Div} {ef es ts : ℤ}
variable (F : DivisorAtlas D b x y q p a c) (S : DivisorAtlas D b y x p q c a)

theorem DivisorAtlas.previous_size (hx : fibre K x ≠ 0) (hq : 0 < q) (ha : 0 < a)
    [FiniteDimensional K (F.C.space (a-1))] :
    finrank K (symbols D b x y q p a c (q*a-1)) ≤ finrank K (F.C.space (a-1)) := by
  have l : (q*a-1)/q = a-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
      omega
    · rw [Nat.sub_add_cancel ha,Nat.mul_comm]
      exact Nat.sub_lt (Nat.mul_pos ha hq) Nat.one_pos
  have inst : FiniteDimensional K (F.C.space ((q*a-1)/q)) := by rw [l]; infer_instance
  have e := F.P.symbol_size hq F.scalars hx F.detects F.marked (F.fits hq (Nat.sub_le (q*a) 1))
  rwa [l] at e

theorem two_curves_defect (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    [FiniteDimensional K (F.C.space (a-1))] [FiniteDimensional K (S.C.space (c-1))]
    (t : D - (a • A + c • B) = T) (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
    increment D b w ≤ finrank K (both v T (fibre K x) (fibre K y)
      (F.image hq) (S.image hp)) + (finrank K (F.C.space (a-1)) + finrank K (S.C.space (c-1))) := by
  obtain ⟨l,u⟩ := defect_bound d v₀ X Y cop hq hp ha hc t wf ws
  refine ⟨l,u.trans (Nat.add_le_add ?_ ?_)⟩
  · exact Submodule.finrank_mono fun _ m => ⟨F.inclusion hq m.1,S.inclusion hp m.2⟩
  · exact Nat.add_le_add (F.previous_size X.nz hq ha) (S.previous_size Y.nz hp hc)

theorem chart_defect (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    [FiniteDimensional K (F.C.space (a-1))] [FiniteDimensional K (S.C.space (c-1))]
    (t : D - (a • A + c • B) = T) (ta : A.1 ≤ T.1) (tb : B.1 ≤ T.1)
    [FiniteDimensional K (S.C.space c)] (hV : (finrank K (S.C.space c) : ℤ) ≤ ts-es)
    (hR : FastRank v T (fibre K x) (fibre K y) (F.image hq) (S.image hp) ef)
    (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
    (increment D b w : ℤ) ≤
      max (finrank K (sections v (T-A)) : ℤ)
        ((finrank K (sections v (T-B)) : ℤ) + ts - (ef+es)) +
        (finrank K (F.C.space (a-1)) + finrank K (S.C.space (c-1))) := by
  obtain ⟨l,u⟩ := two_curves_defect F S d v₀ X Y cop hq hp ha hc t wf ws
  obtain ⟨fd,r⟩ := S.size hp cop.symm
  have z : (finrank K (S.image hp) : ℤ) ≤ ts-es := (Int.ofNat_le.mpr r).trans hV
  refine ⟨l,(Int.ofNat_le.mpr u).trans ?_⟩
  rw [Nat.cast_add,Nat.cast_add]
  exact add_le_add_left (residual_rank X Y ta tb (F.image hq) (S.image hp) z hR) _

end
end EPI.Incidence.Coble.TwoWeights
