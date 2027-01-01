import EPIPaperICutTopImage
import EPIPaperIJointDimensionCriterion
import EPIPaperIResidualCriterion

/-! A two-curve bound without an abstract atlas, its finiteness
assumptions, or any vanishing assumption on the predecessor spaces. -/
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
variable {T B : Div} {j : ℤ} [Infinite K]
variable (U : MarkedCharts v b A x q) (V : MarkedCharts v b B y p)

theorem cut_defect (d : 0 ≤ D.1) (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
    increment D b w ≤ finrank K (both v T (fibre K x) (fibre K y)
      (U.image D y p a c) (V.image D x q c a)) +
      (finrank K (U.cut D y p a c (a-1)) + finrank K (V.cut D x q c a (c-1))) := by
  obtain ⟨l,r⟩ := defect_bound d U.central U.curve V.curve cop hq hp ha hc t wf ws
  refine ⟨l,r.trans (Nat.add_le_add ?_ ?_)⟩
  · exact Submodule.finrank_mono fun _ m => ⟨U.top_inclusion hq m.1,V.top_inclusion hp m.2⟩
  · exact Nat.add_le_add (U.previous_dimension D y p c hq ha) (V.previous_dimension D x q a hp hc)

theorem cut_joint (d : 0 ≤ D.1) (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) :
    finrank K (LinearMap.range (tracePair v T (fibre K x) (fibre K y)
      (U.image D y p a c) (V.image D x q c a))) + genericDim (ordersOf D) (D.1.toNat+1) ≤
      finrank K (sections v T) +
        (finrank K (U.cut D y p a c (a-1)) + finrank K (V.cut D x q c a (c-1))) := by
  have n : max (q*a) (p*c) ≤ max (q*a) (p*c)-1+1 := by omega
  obtain ⟨l,u⟩ := cut_defect U V d cop hq hp ha hc t (max_le_iff.mp n).1 (max_le_iff.mp n).2
  rw [← joint_dimension v T (fibre K x) (fibre K y) (U.image D y p a c) (V.image D x q c a),
    Nat.add_assoc]
  exact Nat.add_le_add_left (l.trans u) _

theorem cut_exact (d : 0 ≤ D.1) (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T)
    (r : finrank K (sections v T) +
        (finrank K (U.cut D y p a c (a-1)) + finrank K (V.cut D x q c a (c-1))) ≤
      finrank K (LinearMap.range (tracePair v T (fibre K x) (fibre K y)
      (U.image D y p a c) (V.image D x q c a))) + (euler D).toNat) :
    genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
    PrimeTest (ordersOf D) (D.1.toNat+1) := by
  have h := Nat.le_of_add_le_add_left ((cut_joint U V d cop hq hp ha hc t).trans r)
  exact upper_exact d (by omega)

end
end EPI.Incidence.Coble.TwoWeights
