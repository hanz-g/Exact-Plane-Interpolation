import EPIMixedRotationLimit
import EPI.TailFast
import EPI.TailRational

/-! Numerical margins and the simple root for unequal multiplicities, I §4. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

def K₀ : ℝ := 10 - 3*r
def E₀ : ℝ := 67*r - 212
def X₀ : ℝ := 19 - 6*r
def B₀ := 12*K₀ - 11*X₀ - E₀

theorem leading :
    K₀ = 11*α+β ∧ E₀+9*α-β = 14*ell0 ∧ β-α-X₀ = 3*ell0 ∧
    B₀-152*α = 19*ell0 := by
  simp only [B₀,K₀,E₀,X₀,α,β,ell0]
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

theorem radicand : B₀^2+152*K₀*(2*X₀-K₀) = (19*ell0)^2 := by
  unfold B₀ K₀ E₀ X₀ ell0
  linear_combination -152*square

theorem ell_pos : 0 < ell0 := by unfold ell0; linarith [root_bounds.1]
theorem alpha_pos : 0 < α := by unfold α; linarith [root_bounds.2]
theorem beta_pos : 0 < β := by unfold β; linarith [root_bounds.1]
theorem ratio_pos : 0 < U := by unfold U; linarith [root_bounds.1]

theorem speed_margins :
    1/3 < Z ∧ Z < 1/2 ∧ 1/2 < Z*U ∧ Z*U < 1 := by
  have j := C_eq
  unfold C at j
  have := root_bounds
  exact ⟨by unfold Z; linarith,by unfold Z; linarith,by linarith,by linarith⟩

def aim : ℝ := 0.776
def share : ℝ := 1 + R/2 - (U - C/2)/2 - aim

theorem share_eq : share = 1 + Z*U^2/2 - (1-Z)*U/2 - 0.776 := by
  unfold share aim
  rw [← Z_eq,C_eq]
  ring

theorem split_margins :
    0 < share ∧ share < 1 ∧
    2.95*ell0 < share * α ∧ share * α < 2.98*ell0 ∧
    10*ell0 < β ∧ α < 5*ell0 := by
  have a : 0.695 < share ∧ share < 0.697 := by
    unfold share aim U R G C
    constructor <;> linarith [root_bounds.1, root_bounds.2]
  have t : 4.26*ell0 < α ∧ α < 4.27*ell0 ∧ 10*ell0 < β := by
    unfold α β ell0
    exact ⟨by linarith [root_bounds.1,root_bounds.2],
      by linarith [root_bounds.1,root_bounds.2],by linarith [root_bounds.1,root_bounds.2]⟩
  have h := mul_lt_mul_of_pos_right a.1 alpha_pos
  have g := mul_lt_mul_of_pos_right a.2 alpha_pos
  exact ⟨by linarith,by linarith,by linarith [ell_pos],by linarith [ell_pos],
    t.2.2,by linarith [ell_pos]⟩

end
end EPI.Mixed
