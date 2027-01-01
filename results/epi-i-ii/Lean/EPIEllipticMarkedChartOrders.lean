import EPIEllipticTateLineThreeSystems

/-! Vanishing orders used for the marked cubic. Exact orders are multiplicative over every coefficient field. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}

def AtOrder (d : ℕ) (x : PowerSeries S) : Prop :=
  ∃ t, IsUnit t ∧ x = X^d * t

theorem AtOrder.dvd (h : AtOrder d x) : X^d ∣ x := by
  obtain ⟨t,_,w⟩ := h
  exact ⟨t,w⟩

theorem AtOrder.strict (h : AtOrder d x) : ¬ X^(d+1) ∣ x := by
  obtain ⟨t,k,rfl⟩ := h
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
  intro e
  exact (isUnit_iff_constantCoeff.mp (isUnit_of_dvd_unit e k)).ne_zero constantCoeff_X

theorem order_zero : AtOrder 0 x ↔ IsUnit x := by simp [AtOrder]

theorem AtOrder.mul (h : AtOrder d x) (k : AtOrder e y) : AtOrder (d+e) (x*y) := by
  obtain ⟨a,f,rfl⟩ := h
  obtain ⟨b,g,rfl⟩ := k
  exact ⟨a*b,f.mul g,by rw [pow_add,mul_mul_mul_comm]⟩

theorem order_of_dvd (h : X^d ∣ x) (g : ¬X^(d+1) ∣ x) : AtOrder d x := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨t,isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr fun v => g ?_),rfl⟩
  rw [pow_succ]
  exact mul_dvd_mul (dvd_refl _) (X_dvd_iff.mpr v)

theorem AtOrder.same (h : AtOrder d x) (l : d < e) (k : project S e y = project S e x) :
    AtOrder d y := by
  have w : X^(d+1) ∣ y - x :=
    (pow_dvd_pow X l).trans ((project_zero _).mp (by rw [map_sub,k,sub_self]))
  apply order_of_dvd
  · simpa using dvd_add ((pow_dvd_pow X (Nat.le_succ d)).trans w) h.dvd
  · exact fun r => h.strict (by simpa using dvd_sub r w)

end
end EPI.Elliptic.MarkedChart
