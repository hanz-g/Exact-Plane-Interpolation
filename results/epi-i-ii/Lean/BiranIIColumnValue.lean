import BiranIIColumnPull

/-! Full coordinate-change interpretation, including the point at infinity. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

theorem column_value (p w : K × K) (c : Layer K k) (z : K × K) :
    homValue (binaryColumns p w k c) z = homValue c (changeColumns p w z) := by
  rcases z with ⟨x,y⟩
  change homValue _ (x,y) = homValue c (y • p + x • w)
  by_cases h : y = 0
  · rw [h,zero_smul,zero_add,hom_smul,infinite_chart]
    change homValue (hasseLayer p k k c) w * x^k = _
    rw [top_hasse,mul_comm]
  rw [affine_chart _ h,binary_chart,restrictLine_eval,← hom_smul,smul_add,smul_smul,
    mul_div_cancel₀ _ h]

theorem recover_columns (g : (K × K) →ₗ[K] (K × K)) :
    changeColumns (g (0,1)) (g (1,0)) = g := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change y • g (0,1) + x • g (1,0) = g (x,y)
  rw [← map_smul,← map_smul,← map_add]
  simp

theorem binary_column_injective [Infinite K] {p w : K × K}
    (h : Function.Surjective (changeColumns p w)) (k : ℕ) :
    Function.Injective (binaryColumns p w k) := by
  intro c d e
  rw [← sub_eq_zero] at e ⊢
  rw [← map_sub] at e
  apply (hom_zero_iff _).mpr
  intro z
  obtain ⟨y,rfl⟩ := h z
  rw [← column_value,e]
  exact (valueMap K k y).map_zero

theorem recover_binary [Infinite K] (g : Layer K k ≃ₗ[K] Layer K k)
    (f : (K × K) ≃ₗ[K] (K × K)) (h : represents g f) :
    binaryColumns (f (0,1)) (f (1,0)) k = g.toLinearMap := by
  apply LinearMap.ext
  intro c
  rw [← sub_eq_zero]
  apply (hom_zero_iff _).mpr
  intro z
  change valueMap K k z _ = 0
  rw [map_sub,sub_eq_zero]
  have e := DFunLike.congr_fun (recover_columns f.toLinearMap) z
  change homValue (binaryColumns (f (0,1)) (f (1,0)) k c) z = homValue (g c) z
  rw [column_value,h]
  exact congrArg (homValue c) e

end
end BiranII
