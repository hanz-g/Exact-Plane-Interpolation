import EPIPaperIComparisonEuler
import EPI.TailDefinitions

/-! The two deficits add to the Euler difference for any signed
ten-point class. Only their sum is independent of the speed. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open FastCurve Cusp BiranII EPIShared.ActualAtSitesMatrix
variable {D T : Div}

def fastLoss (D : Div) (a j : ℤ) : ℤ :=
  j - a*(2*pair D fast + 9*a-11)/2

def slowLoss (D : Div) (a c j : ℤ) : ℤ :=
  c*(2*a - 2*pair D slow-c+1)/2 - j

def remainder (D : Div) (a c : ℕ) := D - (a • fast + c • slow)

theorem loss_fast (D : Div) (a j : ℤ) :
    2 * fastLoss D a j = 2*j - a*(2*pair D fast+9*a-11) := by
  rw [fastLoss,show a*(2*pair D fast+9*a-11) =
      9*(a*(a+1))+2*(a*(pair D fast-10)) by ring]
  have := EPI.Tail.parity a
  omega

theorem loss_slow (D : Div) (a c j : ℤ) :
    2 * slowLoss D a c j = c*(2*a-2*pair D slow-c+1)-2*j := by
  rw [slowLoss,show c*(2*a-2*pair D slow-c+1) =
      2*(c*(a-pair D slow+1))-c*(c+1) by ring]
  have := EPI.Tail.parity c
  omega

theorem loss_sum (D : Div) (a c : ℕ) (j : ℤ) :
    euler (remainder D a c) - euler D = fastLoss D a j + slowLoss D a c j := by
  let U := a • fast + c • slow
  have l : norm U + Kdot U =
      2 * (pair D U + (fastLoss D a j + slowLoss D a c j)) := by
    have h := FastCurve.numbers
    simp only [Prod.mk.injEq,norm,Kdot] at h
    rw [mul_add,mul_add,loss_fast,loss_slow]
    unfold U norm Kdot
    rw [← natCast_zsmul fast a,← natCast_zsmul slow c]
    simp only [pair_add,add_pair,pair_scale,scale_pair,commute slow fast,
      h.1,h.2.1.2.1,h.2.1.2.2,h.2.2.2.1,h.2.2.2.2]
    ring
  have m := euler_sub D U _ l
  change euler (D-U) - _ = _
  omega

end
end EPI.Incidence.Coble.TwoWeights
