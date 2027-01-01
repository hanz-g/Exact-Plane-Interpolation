import EPIPaperIDetectingChart
import EPIPaperIFiniteSymbolKernels

/-! From vanishing on a filtered divisor to a test on the two finite
plane jet matrices. -/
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

def covers (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) : Prop :=
  ∀ F, truncated D b w F → ∃ g, P.divides F g w

theorem no_symbols (hx : fibre K x ≠ 0) (hq : 0 < q)
    (covers : P.covers D b w) (j : P.detects)
    (fits : L.fits P.y p a c w) (van : C.space (w/q) = ⊥) :
    symbols D b x y q p a c w = ⊥ := by
  apply symbols_zero.mpr
  intro F tr h
  obtain ⟨g,d⟩ := covers F tr
  exact P.detect (parameter K) hx j hq h d fits van

theorem equal_nullities (hx : fibre K x ≠ 0) (hq : 0 < q)
    (covers : P.covers D b w) (j : P.detects)
    (fits : L.fits P.y p a c w) (van : C.space (w/q) = ⊥) :
    finrank K (highRows D b x q w) = finrank K (testRows D b x y q p a c w) :=
  (symbol_test _ _ _ _ _ _ _ _ _).mp (P.no_symbols hx hq covers j fits van)

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
