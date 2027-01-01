import EPIPaperIScalarOriginEleven

/-! Dividing out a common marked point costs at most one coefficient. Units from the two chosen frames need not agree. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}

theorem AtOrder.ratio (h : AtOrder d a) (k : AtOrder d b) :
    ∃ t : (PowerSeries S)ˣ, a = b * t.val := by
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := h
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := k
  exact ⟨v⁻¹*u,by rw [mul_assoc,Units.val_mul,Units.mul_inv_cancel_left]⟩

theorem AtOrder.divides (h : AtOrder d a) (k : d ≤ 1) : a ∣ X := by
  obtain ⟨t,h,rfl⟩ := h
  have w := pow_dvd_pow (X : PowerSeries S) k
  rw [pow_one] at w
  exact (dvd_trans (show X^d * t ∣ (X : PowerSeries S)^d from by
    obtain ⟨u,rfl⟩ := h
    exact ⟨(↑u⁻¹),by rw [mul_assoc,Units.mul_inv,mul_one]⟩) w)

theorem divide_jet (h : a ∣ X) (k : project S 12 (a*x) = project S 12 (a*y)) :
    project S 11 x = project S 11 y := by
  obtain ⟨t,j⟩ := h
  have e : X^12 ∣ a * (x-y) :=
    (project_zero _).mp (by rw [mul_sub,map_sub,k,sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub,project_zero]
  apply (mul_dvd_mul_iff_left X_ne_zero).mp
  rw [← pow_succ']
  exact (show X^12 ∣ X*(x-y) from by
    rw [show X*(x-y) = t*(a*(x-y)) by rw [j];ring]
    exact dvd_mul_of_dvd_right e _)

end
end EPI.Elliptic.MarkedChart
