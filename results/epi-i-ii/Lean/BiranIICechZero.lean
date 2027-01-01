import BiranIICechDelta

/-! Coefficients in a common function field identify the Čech equalizer
    with the intersection of regularity conditions. -/
namespace BiranII
open Module
noncomputable section
variable {K L ρ : Type*} [Field K] [Field L] [Algebra K L]
  (R : ρ → CoefficientChart K L)

def coefficientMap : L →ₗ[K] (ρ → L) :=
  LinearMap.pi fun i => LinearMap.mulRight K (R i).frame

theorem coefficient_injective [Nonempty ρ] : Function.Injective (coefficientMap R) := by
  intro z w e
  obtain ⟨i⟩ := ‹Nonempty ρ›
  exact mul_right_cancel₀ (R i).unit (congrFun e i)

theorem coefficient_equalizer [Nonempty ρ] :
    (legSections R).map (coefficientMap R) = cechZero R := by
  ext x
  rw [Submodule.mem_map,mem_cech_zero]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(mem_legs R z).mp hz,fun i j => mul_right_comm z (R i).frame (R j).frame⟩
  rintro ⟨hx,h⟩
  obtain ⟨a⟩ := ‹Nonempty ρ›
  let z := x a / (R a).frame
  have e (i : ρ) : z * (R i).frame = x i := by
    unfold z
    rw [div_mul_eq_mul_div,h, mul_div_cancel_right₀ _ (R a).unit]
  exact ⟨z,(mem_legs R z).mpr (fun i => by rw [e]; exact hx i),funext e⟩

theorem cech_equiv [Nonempty ρ] :
    Nonempty (legSections R ≃ₗ[K] cechZero R) := by
  rw [← coefficient_equalizer]
  exact ⟨Submodule.equivMapOfInjective _ (coefficient_injective R) _⟩

end
end BiranII
