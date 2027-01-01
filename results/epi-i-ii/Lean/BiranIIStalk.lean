import BiranIIPullback

/-! Orders of rational functions measured in a chart stalk, written
    with explicit nonvanishing denominators. -/
namespace BiranII
noncomputable section
variable {K A L : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra A L] (p : A →ₐ[K] K)

def stalkOrder (n : ℕ) (z : L) : Prop :=
  ∃ a b : A, a ∈ atPoint p ^ n ∧ p b ≠ 0 ∧ z * algebraMap A L b = algebraMap A L a

theorem stalk_add {n : ℕ} {z t : L} (h : stalkOrder p n z) (g : stalkOrder p n t) :
    stalkOrder p n (z+t) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,f⟩ := g
  refine ⟨a*d+c*b,b*d,add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hc),
    by rw [map_mul];exact mul_ne_zero hb hd,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,← e,← f]
  ring

theorem stalk_mul {r s : ℕ} {z t : L} (h : stalkOrder p r z) (g : stalkOrder p s t) :
    stalkOrder p (r+s) (z*t) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,f⟩ := g
  refine ⟨a*c,b*d,by rw [pow_add]; exact Ideal.mul_mem_mul ha hc,
    by rw [map_mul];exact mul_ne_zero hb hd,?_⟩
  rw [map_mul,map_mul,← e,← f]
  ring

theorem stalk_regular {a : A} {n : ℕ} (ha : a ∈ atPoint p ^ n) :
    stalkOrder p n (algebraMap A L a) :=
  ⟨a,1,ha,by rw [map_one];exact one_ne_zero,by rw [map_one,mul_one]⟩

end
end BiranII
