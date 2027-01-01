import BiranIIStalkSpace

/-! Equality inside the common function field forces equality of
    residues. No compatibility of evaluation maps has to be guessed. -/
namespace BiranII
noncomputable section
variable {K L A B : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [Algebra A L] [IsScalarTower K A L]
  [CommRing B] [Algebra K B] [Algebra B L] [IsScalarTower K B L]
  [IsFractionRing A L] [IsFractionRing B L]
  (p : A →ₐ[K] K) (q : B →ₐ[K] K)

theorem inverse_nonzero {a : A} (h : (algebraMap A L a)⁻¹ ∈ stalkSpace p L)
    (ha : algebraMap A L a ≠ 0) : p a ≠ 0 := by
  obtain ⟨b,c,_,hc,e⟩ := h
  have f : c = a*b := by
    apply IsFractionRing.injective A L
    rw [map_mul,← e,mul_inv_cancel_left₀ ha]
  intro hz
  rw [f,map_mul,hz,zero_mul] at hc
  exact hc rfl

theorem stalk_place (h : stalkSpace p L = stalkSpace q L) : samePlace p q L := by
  intro a
  have hr : algebraMap A L a ∈ stalkSpace p L := stalk_regular p (n := 0) (by simp)
  rw [h] at hr
  obtain ⟨c,b,_,hb,e⟩ := hr
  refine ⟨c,b,hb,?_,e⟩
  by_contra hx
  let d := c - algebraMap K B (p a) * b
  have hd : q d ≠ 0 := by
    unfold d
    rw [map_sub,map_mul,q.commutes]
    exact sub_ne_zero.mpr hx
  have hn : algebraMap B L d ≠ 0 := fun hz =>
    hd (by rw [IsFractionRing.to_map_eq_zero_iff.mp hz,map_zero])
  have f : algebraMap A L (centerFun p a) * algebraMap B L b = algebraMap B L d := by
    unfold d centerFun
    rw [map_sub,sub_mul,e,map_sub,map_mul,← IsScalarTower.algebraMap_apply K A L,
      ← IsScalarTower.algebraMap_apply K B L]
  have hp := left_ne_zero_of_mul (show algebraMap A L (centerFun p a) *
    algebraMap B L b ≠ 0 from ne_of_eq_of_ne f hn)
  have he : (algebraMap A L (centerFun p a))⁻¹ ∈ stalkSpace q L := by
    refine ⟨b,d,by simp,hd,?_⟩
    rw [← f,inv_mul_cancel_left₀ hp]
  rw [← h] at he
  exact inverse_nonzero p he hp (center_mem p a)

theorem stalk_iff_place : stalkSpace p L = stalkSpace q L ↔ mutualPlace p q L :=
  ⟨fun h => ⟨stalk_place p q h,stalk_place q p h.symm⟩,mutual_stalk p q⟩

end
end BiranII
