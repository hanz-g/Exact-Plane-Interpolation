import BiranIIRevisedLift

/-! Incidence on a second chart can be expressed in terms of the
    two rational descriptions of the same local ring. -/
namespace BiranII
noncomputable section
variable {K A B L : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field L] [Algebra A L] [Algebra B L]
  (p : A →ₐ[K] K) (q : B →ₐ[K] K)

def mutualPlace (L : Type*) [Field L] [Algebra A L] [Algebra B L] : Prop :=
  samePlace p q L ∧ samePlace q p L

theorem point_nonzero [CharZero K] [IsFractionRing A L] [IsFractionRing B L]
    (T : Frame K A) (h : samePlace p q L) : atPoint q ≠ ⊥ := by
  let a := centerFun p T.y
  have e : p a = 0 := center_mem p T.y
  obtain ⟨c,b,hb,hc,hf⟩ := h a
  rw [e,zero_mul] at hc
  intro h0
  have hm : c ∈ atPoint q := hc
  rw [h0,Submodule.mem_bot] at hm
  rw [hm,map_zero] at hf
  have hn : algebraMap B L b ≠ 0 := fun hz =>
    hb (by rw [IsFractionRing.to_map_eq_zero_iff.mp hz,map_zero])
  have ha : a = 0 := IsFractionRing.to_map_eq_zero_iff.mp
    ((mul_eq_zero.mp hf).resolve_right hn)
  exact parameter_nonzero T p ha

theorem common_order {v : L} (h : samePlace q p L)
    (hv : stalkOrder q 0 v) : stalkOrder p 0 v := by
  obtain ⟨a,b,_,hb,e⟩ := hv
  obtain ⟨c,d,hd,_,hc⟩ := h a
  obtain ⟨s,t,ht,hs,he⟩ := h b
  refine ⟨c*t,s*d,by simp,?_,?_⟩
  · rw [map_mul,hs]
    exact mul_ne_zero (mul_ne_zero hb ht) hd
  rw [map_mul,map_mul,← hc,← he,← e]
  ring

end
end BiranII
