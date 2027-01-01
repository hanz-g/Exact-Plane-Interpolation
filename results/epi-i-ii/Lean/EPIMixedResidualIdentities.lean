import EPIMixedParameterSelection
import EPIPaperILinkedEulerSplit

/-! Apply the parameter formulas to the signed ten-point lattice. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}


def numbers (D : Div) : Data := ⟨Kdot D, pair D fast, -pair D slow⟩

def residual (D : Div) (P : Powers) : Div :=
  TwoWeights.remainder D P.a.toNat P.b.toNat

theorem Contact.residual_eq (h : Contact P z) (D : Div) :
    residual D P = D - (P.a • fast + P.b • slow) := by
  have := h.left
  have := h.right
  rw [residual,TwoWeights.remainder,← natCast_zsmul,← natCast_zsmul slow,
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]

theorem Contact.deficits (h : Contact P z) (D : Div) :
    euler (residual D P) - euler D = (numbers D).ef P z + (numbers D).es P z := by
  have := h.left
  have := h.right
  have m := loss_sum D P.a.toNat P.b.toNat (floorSum P.b z)
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)] at m
  simpa only [residual,fastLoss,slowLoss,numbers,Data.ef,Data.es,mul_neg,sub_eq_add_neg,neg_neg] using m

theorem Contact.pairs (h : Contact P z) (D : Div) :
    pair (residual D P) fast = (numbers D).tf P ∧
    pair (residual D P) slow = (numbers D).ts P ∧
    Kdot (residual D P) = Kdot D - 11*P.a-P.b := by
  have g := FastCurve.numbers
  simp only [Prod.mk.injEq,EPI.Incidence.Coble.norm,Kdot] at g
  rw [h.residual_eq]
  simp only [numbers,Data.tf,Data.ts,Kdot,sub_eq_add_neg,pair_add,pair_neg,
    pair_scale,commute slow fast,g.1,g.2.1.2.1,g.2.1.2.2,g.2.2.2.1,g.2.2.2.2]
  exact ⟨by ring,by ring,by ring⟩

theorem Contact.residual_euler (h : Contact P z) (D : Div) :
    (euler (residual D P):ℝ) = euler D + (numbers D).deficit P := by
  rw [← Data.split (numbers D) _ z,← Int.cast_add,← h.deficits D,Int.cast_sub]
  ring

end
end EPI.Mixed
