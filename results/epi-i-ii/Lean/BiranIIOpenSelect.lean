import BiranIIContract

/-! Rational points of an open immersion, and separation of its functions. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
  (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

theorem open_select (c : A) [IsLocalization.Away c B] (p : A →ₐ[K] K) (h : p c ≠ 0) :
    ∃ q : B →ₐ[K] K, contractPoint A q = p := by
  refine ⟨IsLocalization.Away.liftAlgHom c (isUnit_iff_ne_zero.mpr h),?_⟩
  apply AlgHom.ext
  intro a
  change IsLocalization.Away.liftAlgHom c (isUnit_iff_ne_zero.mpr h)
    (algebraMap A B a) = p a
  rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  rfl

theorem open_separates [IsDomain A] (c : A) [IsLocalization.Away c B] (hc : c ≠ 0)
    (sep : ∀ a : A, (∀ p : A →ₐ[K] K, p a = 0) → a = 0) :
    ∀ b : B, (∀ q : B →ₐ[K] K, q b = 0) → b = 0 := by
  intro b hb
  let t := IsLocalization.Away.sec c b
  have ht : b * algebraMap A B (c ^ t.2) = algebraMap A B t.1 :=
    IsLocalization.Away.sec_spec c b
  have hn : t.1*c = 0 := by
    apply sep
    intro p
    rw [map_mul]
    by_cases hp : p c = 0
    · exact mul_eq_zero_of_right _ hp
    obtain ⟨q,rfl⟩ := open_select B c p hp
    change q (algebraMap A B t.1) * _ = _
    rw [← ht,map_mul,hb,zero_mul,zero_mul]
  have hz := (mul_eq_zero.mp hn).resolve_right hc
  rw [hz,map_zero,map_pow] at ht
  exact ((IsLocalization.Away.algebraMap_isUnit c (S := B)).pow t.2).mul_left_eq_zero.mp ht

end
end BiranII
