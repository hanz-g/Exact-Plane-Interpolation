import BiranIILocalTwist
import BiranIIStalkPower

/-! The weight read on an actual localized exceptional chart descends
    along any one regular parameter. -/
namespace BiranII
noncomputable section
variable {K A L : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra A L] [IsFractionRing A L]
  (p : A →ₐ[K] K) {s f a : A} {n : ℕ}

theorem one_chart_order (hs : p s ≠ 0) (hf : f ∈ atPoint p) (hn : f ≠ 0)
    (he : ∀ (r : ℕ) (b : A), f^r * b ∈ atPoint p ^ (r+n) → b ∈ atPoint p ^ n)
    (h : algebraMap A L a / (algebraMap A L f)^n ∈ localRees (atPoint p) f s L) :
    a ∈ atPoint p ^ n := by
  have ns : algebraMap A L s ≠ 0 := fun e => hs (by rw [IsFractionRing.to_map_eq_zero_iff.mp e,map_zero])
  have nf : algebraMap A L f ≠ 0 := fun e => hn (IsFractionRing.to_map_eq_zero_iff.mp e)
  obtain ⟨q,hq⟩ := (clear_local_rees _ _ _ ns).mp h
  obtain ⟨r,b,hb,e⟩ := chart_fraction (atPoint p) f hf hn hq
  have e' : f^r * (a*s^q) = b * f^n := by
    apply IsFractionRing.injective A L
    rw [map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,← e,div_mul_eq_mul_div,
      mul_comm ((algebraMap A L f)^r),mul_right_comm (_ / _),div_mul_cancel₀ _ (pow_ne_zero n nf)]
  refine cancel_unit_power p (b := s ^ q) (by rw [map_pow];exact pow_ne_zero q hs) n a (he r _ ?_)
  rw [e',pow_add]
  exact Ideal.mul_mem_mul hb (Ideal.pow_mem_pow hf n)

omit [IsFractionRing A L] in
theorem twist_up (I : Ideal A) (hs : a ∈ I ^ n) (s : A) :
    localTwist I s n (algebraMap A L a) :=
  fun f _ _ => Algebra.subset_adjoin (.inl (chart_power I f n hs))

end
end BiranII
