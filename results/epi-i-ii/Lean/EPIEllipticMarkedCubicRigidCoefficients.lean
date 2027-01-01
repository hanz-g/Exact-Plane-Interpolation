import EPIEllipticMarkedCubicPrimitive

/-! Over any characteristic-zero domain the five quantities a₁, b₂, a₃, c₄ and c₆ determine the whole Weierstrass equation. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (W W' : WeierstrassCurve R)

theorem eq_of_five (h₁ : W.a₁ = W'.a₁) (h₂ : W.b₂ = W'.b₂)
    (h₃ : W.a₃ = W'.a₃) (h₄ : W.c₄ = W'.c₄) (h₆ : W.c₆ = W'.c₆) : W = W' := by
  have a₂ : W.a₂ = W'.a₂ := by
    rw [b₂,b₂,h₁] at h₂
    exact mul_left_cancel₀ (by norm_num : (4:R) ≠ 0) (add_left_cancel h₂)
  have b₄' : W.b₄ = W'.b₄ := by
    rw [c₄,c₄,h₂] at h₄
    exact mul_left_cancel₀ (by norm_num : (24:R) ≠ 0) (sub_right_inj.mp h₄)
  have a₄ : W.a₄ = W'.a₄ := by
    rw [b₄,b₄,h₁,h₃] at b₄'
    exact mul_left_cancel₀ (by norm_num : (2:R) ≠ 0) (add_right_cancel b₄')
  have b₆' : W.b₆ = W'.b₆ := by
    rw [c₆,c₆,h₂,b₄'] at h₆
    exact mul_left_cancel₀ (by norm_num : (216:R) ≠ 0) (sub_right_inj.mp h₆)
  have a₆ : W.a₆ = W'.a₆ := by
    rw [b₆,b₆,h₃] at b₆'
    exact mul_left_cancel₀ (by norm_num : (4:R) ≠ 0) (add_left_cancel b₆')
  exact WeierstrassCurve.ext h₁ a₂ h₃ a₄ a₆

end
end EPI.Elliptic.MarkedCubic
