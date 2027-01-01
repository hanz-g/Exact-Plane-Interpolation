import BiranIIOriginalTauFlatPowerTransfer

/-! The same ordered two graph pivots remain a regular pair under the
actual flat selected coefficient extension, and under any subsequent
literal principal localization. This includes the quotient by the first
pivot, not only the two separate nonzero-divisor tests. -/
namespace BiranII.NativeFlatRegularPair
open BiranII.OriginalTauFlatPowerTransfer
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u

private theorem nz_of_left {A : Type u} [CommRing A] {a : A}
    (h : IsLeftRegular a) : a ∈ A⁰ := by
  apply isRegular_iff_mem_nonZeroDivisors.mp
  exact ⟨h,fun x y hxy => h (by simpa only [mul_comm] using hxy)⟩

theorem actual_native_flat_mapped_regular_pair
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (a b : A) (ha : a ∈ A⁰) (hb : b ∈ A⁰)
    (hbar : Ideal.Quotient.mk (Ideal.span ({a} : Set A)) b ∈
      (A ⧸ Ideal.span ({a} : Set A))⁰) :
    algebraMap A B a ∈ B⁰ ∧ algebraMap A B b ∈ B⁰ ∧
      Ideal.Quotient.mk (Ideal.span ({algebraMap A B a} : Set B)) (algebraMap A B b) ∈
      (B ⧸ Ideal.span ({algebraMap A B a} : Set B))⁰ := by
  have ha' : IsSMulRegular A a := isLeftRegular_iff.mp
    (isRegular_iff_mem_nonZeroDivisors.mpr ha).left
  have hb' : IsSMulRegular A b := isLeftRegular_iff.mp
    (isRegular_iff_mem_nonZeroDivisors.mpr hb).left
  let I : Ideal A := Ideal.span ({a} : Set A)
  have hq := flat_extension_quotient_scalar_regular B I b
    (isRegular_iff_mem_nonZeroDivisors.mpr hbar).left
  have hi : I.map (algebraMap A B) = Ideal.span ({algebraMap A B a} : Set B) := by
    change (Ideal.span ({a} : Set A)).map (algebraMap A B) = _
    rw [Ideal.map_span,Set.image_singleton]
  exact ⟨nz_of_left (ha'.of_flat (S := B)).isLeftRegular,
    nz_of_left (hb'.of_flat (S := B)).isLeftRegular,nz_of_left (hi ▸ hq)⟩

end
end BiranII.NativeFlatRegularPair
