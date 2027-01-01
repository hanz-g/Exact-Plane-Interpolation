import EPIPaperIPropositionFourOne
import EPILoopSlotCoordinates

/-! The inputs to Propositions 5.1 and 6.1. The orders in the two loops use the actual marking. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

open EPI.Tail (root_bounds U_eq Z_eq)

def centreRatio := α / β

theorem elliptic_centre :
    0.41 < centreRatio ∧ centreRatio < 0.46 ∧
    β = (10-3*r)/(11*centreRatio+1) := by
  have b := beta_pos
  have s : 0.41 < centreRatio :=
    (lt_div_iff₀ b).mpr (by unfold α β; linarith [root_bounds.2])
  refine ⟨s,(div_lt_iff₀ b).mpr (by unfold α β; linarith [root_bounds.1]),?_⟩
  apply (eq_div_iff (show 11*centreRatio+1 ≠ 0 by linarith)).mpr
  rw [mul_add,← mul_assoc,mul_comm β 11,mul_assoc,centreRatio,mul_div_cancel₀ _ b.ne']
  unfold α β
  ring

def slack (P : Powers) (z : ℚ) := P.ratio - (z:ℝ) * P.ratio^2

def Window (D : Div) (P : Powers) (z : ℚ) : Prop :=
  2.37 ≤ P.ratio ∧ 0 < slack P z ∧ slack P z ≤ 1/15 ∧
  P.ratio + slack P z ≤ 2.472 ∧
  0.74 ≤ (numbers D).nominal P z ∧ (numbers D).nominal P z ≤ 0.84


variable {ι : Type*} {l : Filter ι} {q : ι → Div} {m : ι → ℝ}
  {d : ℝ} {w : Ten → ℝ} {a : ι → ℤ} {u : ℝ}

variable {p : ι → Powers} {y : ι → ℚ}

theorem Limits.window (h : Limits l q m p y) :
    ∀ᶠ i in l, Window (q i) (p i) (y i) := by
  have s := h.ratio.sub (h.speed.mul (h.ratio.pow 2))
  rw [Z_eq] at s
  have v : 2.37 < U ∧ 0 < U - EPI.Tail.R ∧ U - EPI.Tail.R < 1/15 ∧
      U + (U - EPI.Tail.R) < 2.472 := by
    unfold EPI.Tail.R U EPI.Tail.G
    exact ⟨by linarith [root_bounds.1],by linarith [root_bounds.2],
      by linarith [root_bounds.1],by linarith [root_bounds.1]⟩
  filter_upwards [h.ratio.eventually_const_lt v.1,s.eventually_const_lt v.2.1,
    s.eventually_lt_const v.2.2.1,(h.ratio.add s).eventually_lt_const v.2.2.2,
    h.nominal.eventually_const_lt (show (0.74:ℝ)<0.776 by norm_num),
    h.nominal.eventually_lt_const (show (0.776:ℝ)<0.84 by norm_num)] with i a b c d e f
  exact ⟨a.le,b,c.le,d.le,e.le,f.le⟩

end
end EPI.Mixed
