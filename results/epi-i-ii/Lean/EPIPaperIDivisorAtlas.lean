import EPIPaperIPlaneToCurveTop
import EPIPaperIFiniteLinkedComparison

/-! Bundle only the chart data needed for a restriction. Vanishing
and rank estimates are separate inputs. -/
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


structure DivisorAtlas (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (q p a c : ℕ) where
  C : FlagAtlas.{u,v,w} K
  L : C.Total q
  P : L.Pullback x y (tau K)
  scalars : P.scalars
  marked : P.marked D b
  detects : P.detects
  flag : ∀ i j, j ≤ a → profileIdeals ((L.X i).red (P.y i)) q p a c j ≤ C.I i j

namespace DivisorAtlas
variable (G : DivisorAtlas D b x y q p a c)

def image (hq : 0 < q) := G.P.top hq G.scalars a c

theorem fits (hq : 0 < q) (hw : w ≤ q*a) : G.L.fits G.P.y p a c w := by
  intro i j e
  have t : w/q ≤ q*a/q := Nat.div_le_div_right hw
  exact G.flag i j (e.trans (t.trans (Nat.mul_div_cancel_left _ hq).le))

theorem predecessor (hx : fibre K x ≠ 0) (hq : 0 < q) (ha : 0 < a)
    (van : G.C.space (a-1) = ⊥) :
    finrank K (highRows D b x q (q*a-1)) = finrank K (testRows D b x y q p a c (q*a-1)) :=
  G.P.previous hx hq ha G.marked G.detects (G.fits hq (Nat.sub_le _ _)) van

theorem inclusion (hq : 0 < q) : topImages D b x y p a c hq ≤ G.image hq :=
  G.P.top_le hq G.scalars G.marked (G.fits hq le_rfl)

theorem size (hq : 0 < q) (cop : IsRelPrime (fibre K x) (fibre K y))
    [FiniteDimensional K (G.C.space a)] :
    FiniteDimensional K (G.image hq) ∧ finrank K (G.image hq) ≤ finrank K (G.C.space a) :=
  G.P.top_size hq G.scalars G.detects cop a c

end DivisorAtlas

end
end EPI.Incidence.Coble.TwoWeights
