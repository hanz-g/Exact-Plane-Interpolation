import BiranIIPhysicalChart
import BiranIIProjectiveDegree

/-! Off the exceptional fibres a twisted section on an isolated
    Rees chart is ordinary regular. The denominator f is invertible
    at the chosen point and the weight is arbitrary. -/
namespace BiranII
noncomputable section
variable {K A L : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra A L] [IsFractionRing A L]

theorem twist_outside (p q : A →ₐ[K] K) (h : p ≠ q) {s : A} (hs : p s ≠ 0)
    {n : ℕ} {z : L} (e : localTwist (atPoint q) s n z) : stalkOrder p 0 z := by
  obtain ⟨f,hf,hq⟩ := distinguish h
  have hf' : f ≠ 0 := fun k => hf (by rw [k,map_zero])
  have hs' : algebraMap A L s ≠ 0 := fun k =>
    hs (by rw [IsFractionRing.to_map_eq_zero_iff.mp k,map_zero])
  have ne : algebraMap A L f ≠ 0 := fun k => hf' (IsFractionRing.to_map_eq_zero_iff.mp k)
  have hm : f ∈ atPoint q := hq
  obtain ⟨r,hr⟩ := (clear_local_rees _ f s hs').mp (e f hm hf')
  obtain ⟨d,a,_,ha⟩ := chart_fraction (atPoint q) f hm hf' hr
  refine ⟨a*f^n,s^r*f^d,by simp,by
    rw [map_mul,map_pow,map_pow];exact mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hf),?_⟩
  rw [map_mul,map_pow,map_pow,map_mul,map_pow,← ha,mul_right_comm (_ / _ * _),
    mul_right_comm (_ / _),div_mul_cancel₀ _ (pow_ne_zero n ne),mul_assoc]

end
end BiranII
