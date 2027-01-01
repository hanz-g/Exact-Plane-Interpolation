import BiranIIStalkPower

/-! Transfer a point order across an overlap. Data consist of rational
    representatives for regular functions at the same marked point. -/
namespace BiranII
noncomputable section
variable {K A B L : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Field L] [Algebra A L] [Algebra B L] (p : A →ₐ[K] K) (q : B →ₐ[K] K)

def samePlace (L : Type*) [Field L] [Algebra A L] [Algebra B L] : Prop :=
  ∀ a : A, ∃ c b : B, q b ≠ 0 ∧ q c = p a * q b ∧
    algebraMap A L a * algebraMap B L b = algebraMap B L c

theorem overlap_power (h : samePlace p q L) {n : ℕ} {a : A}
    (ha : a ∈ atPoint p ^ n) : stalkOrder q n (algebraMap A L a) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨c,b,hb,_,e⟩ := h a
    exact ⟨c,b,by simp,hb,e⟩
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b hb c hc
      obtain ⟨d,f,hf,he,g⟩ := h c
      have hr : d ∈ atPoint q ^ 1 := by
        rw [pow_one,mem_atPoint,he,(mem_atPoint p).mp hc,zero_mul]
      rw [map_mul]
      exact stalk_mul q (ih hb) ⟨d,f,hr,hf,g⟩
    · intro b c hb hc
      rw [map_add]
      exact stalk_add q hb hc

theorem overlap_section [IsFractionRing B L] (h : samePlace p q L)
    {v : L} (hv : stalkOrder q 0 v) {n : ℕ} {a : A}
    (ha : a ∈ atPoint p ^ n) (z : B) (hz : algebraMap B L z = algebraMap A L a * v) :
    z ∈ atPoint q ^ n := by
  rw [← stalk_power (L := L) q z n,hz]
  exact stalk_mul q (overlap_power p q h ha) hv

end
end BiranII
