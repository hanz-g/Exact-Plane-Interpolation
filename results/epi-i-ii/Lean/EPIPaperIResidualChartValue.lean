import EPIPaperIChartTopRestriction
import EPIPaperIChartHasseTest

/-! Compute the top value of an actual lifted jet on every chart. -/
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

variable {F G : coeffRing K}

theorem same_reduction (i : C.chart) (h : fibre K F = fibre K G) :
    (L.X i).ρ (P.φ i F) = (L.X i).ρ (P.φ i G) := by
  obtain ⟨z,eq⟩ := (parameter K).ker (F-G) (by rw [map_sub,h,sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub,eq,map_mul,P.base,map_mul,(L.X i).param.vanish,zero_mul]

theorem top_value (hq : 0 < q) (h : F ∈ allowed x y (tau K) q p a c (q*a))
    {g : ∀ i, (L.X i).total} (d : P.divides F g (q*a))
    (e : fibre K F = fibre K x ^ a * fibre K G) (i : C.chart) :
    (L.X i).red (P.d i) *
      (L.X i).read hq (allowed_le _ _ _ _ _ _ _ _ (P.allowed_on_charts hq h d i)) (Fin.last _) =
      (L.X i).red (P.u i) ^ a * (L.X i).red (P.φ i G) := by
  rw [← map_pow, ← map_mul]
  apply WeightChart.divided_last
  have hf : (L.X i).ρ (P.d i * g i) = (L.X i).ρ (P.φ i F) := by
    obtain ⟨s,l⟩ := d i
    symm
    apply sub_eq_zero.mp
    rw [← map_sub,l,map_mul,map_pow,(L.X i).param.vanish,zero_pow (Nat.succ_ne_zero _),zero_mul]
  rw [hf, P.same_reduction i (G:=x^a*G) (by rw [map_mul,map_pow,e]),
      map_mul,map_pow,P.eq,map_mul,map_pow,map_add,map_mul,map_mul,map_pow,
      (L.X i).param.vanish,zero_pow hq.ne',zero_mul,add_zero,map_mul,map_pow,mul_pow]
  ac_rfl

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
