import EPIPaperICobleNativeLinearRowConormalScale
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
set_option autoImplicit false
universe u
variable {A : Type u} [CommRing A]
theorem actual_native_conormal_scale_change_representatives
    (I : Ideal A) (x y x₀ y₀ s : A)
    (hx : x-x₀∈I^2) (hy : y-y₀∈I^2) (h : y₀-s*x₀∈I^2) :
    y-s*x∈I^2 := by
  have he : y-s*x=(y-y₀)+(y₀-s*x₀)-s*(x-x₀) := by ring
  rw [he]
  exact (I^2).sub_mem ((I^2).add_mem hy h) ((I^2).mul_mem_left s hx)

theorem actual_native_conormal_same_class_change_representatives
    (I : Ideal A) (x y x₀ y₀ : A)
    (hx : x-x₀∈I^2) (hy : y-y₀∈I^2) (h : y₀-x₀∈I^2) :
    y-x∈I^2 := by
  simpa only [one_mul] using actual_native_conormal_scale_change_representatives I x y x₀ y₀ 1 hx hy
    (by simpa only [one_mul] using h)
end EPIPaperI.CobleSecondBlowupChart
