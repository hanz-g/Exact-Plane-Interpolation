import EPI.TailConstants

/-! Rational enclosures for (12.4), the two elliptic coefficients and two affine coefficients of s. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

theorem base_bounds : 0.00899076 < ell0 ∧ ell0 < 0.00899077 := by
  unfold ell0
  constructor <;> linarith only [root_bounds]

theorem fastconstant_bounds : 4.2623 < A ∧ A < 4.2624 := by
  unfold A
  constructor <;> linarith only [root_bounds]

theorem slowconstant_bounds : 10.1913 < B ∧ B < 10.1914 := by
  unfold B
  constructor <;> linarith only [root_bounds]

theorem ratio_bounds : 2.391021 < U ∧ U < 2.391022 := by
  unfold U
  constructor <;> linarith only [root_bounds]

theorem slope_bounds : -3.324401 < G ∧ G < -3.324400 := by
  unfold G
  constructor <;> linarith only [root_bounds]

theorem gap_constant_bounds : 0.039822 < U-R ∧ U-R < 0.039824 := by
  unfold U R G
  constructor <;> linarith only [root_bounds]

theorem rate_bounds : 0.41126565 < Z ∧ Z < 0.41126566 := by
  unfold Z
  constructor <;> linarith only [root_bounds]

theorem multiple_bounds : 1.96668 < C ∧ C < 1.96670 := by
  unfold C
  constructor <;> linarith only [root_bounds]

theorem exponent_bounds : 0.08435 < 73-23*r-2*β ∧ 73-23*r-2*β < 0.08436 := by
  unfold β
  constructor <;> linarith only [root_bounds]

theorem beta_bounds : 0.09162 < β ∧ β < 0.09163 := by
  unfold β
  constructor <;> linarith only [root_bounds]

theorem M_bounds : 351.72513 < M ∧ M < 351.72515 := by
  unfold M
  constructor <;> linarith only [root_bounds]

theorem N_bounds : 28.53856 < N ∧ N < 28.53857 := by
  unfold N
  constructor <;> linarith only [root_bounds]

end
end EPI.Tail
