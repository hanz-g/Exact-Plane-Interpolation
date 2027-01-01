import EPIPaperIChartSymbolTest
import EPIPaperIMovingMarkDivision

/-! Check a pair of coordinate divisibilities per chart once for all
sections and all truncation lengths. A chart disjoint from the marks
has unit denominator and can take e = 1. -/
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

variable {C : FlagAtlas.{u,v,w} K} {L : C.Total q}

namespace FlagAtlas.Total.Pullback
variable (P : L.Pullback x y (tau K))

def marked (D : Div) (b : Ten → PowerSeries K × PowerSeries K) : Prop :=
  ∀ i, ∃ k e, (∀ j, e ∣ P.φ i (coord (b k) j)) ∧ P.d i ∣ e^(ordersOf D k)

theorem covered (sites : P.marked D b) (w : ℕ) : P.covers D b w := by
  intro F tr
  have each (i : C.chart) :
      ∃ f, (L.X i).t^(w+1) ∣ P.φ i F - P.d i * f := by
    obtain ⟨k,e,h,u,eq⟩ := sites i
    obtain ⟨f,l⟩ := tr.exceptional (P.φ i) (P.base i) k h
    rw [eq,mul_assoc] at l
    exact ⟨u*f,l⟩
  exact Classical.axiomOfChoice each

theorem previous (hx : fibre K x ≠ 0) (hq : 0 < q) (ha : 0 < a)
    (sites : P.marked D b) (j : P.detects)
    (fits : L.fits P.y p a c (q*a-1)) (van : C.space (a-1) = ⊥) :
    finrank K (highRows D b x q (q*a-1)) = finrank K (testRows D b x y q p a c (q*a-1)) := by
  apply P.equal_nullities hx hq (P.covered sites _) j fits
  have l : (q*a-1)/q = a-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
      omega
    · rw [Nat.sub_add_cancel ha,Nat.mul_comm]
      exact Nat.sub_lt (Nat.mul_pos ha hq) Nat.one_pos
  rwa [l]

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
