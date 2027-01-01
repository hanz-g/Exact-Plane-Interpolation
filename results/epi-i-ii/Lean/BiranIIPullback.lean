import BiranIIExceptional
import BiranIIDescent

/-! The ideal-power conditions are exactly the twisted-section conditions
    on all affine charts A[m/f] of the blowup. -/
namespace BiranII
open Module
noncomputable section
variable {K A L : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]

def exceptionalOrder (I : Ideal A) (n : ℕ) (z : L) : Prop :=
  ∀ f ∈ I, f ≠ 0 → z / (algebraMap A L f)^n ∈ reesChart I f L

omit [IsDomain A] [IsFractionRing A L] in
theorem ideal_exceptional (I : Ideal A) {n : ℕ} {a : A} (ha : a ∈ I^n) :
    exceptionalOrder I n (algebraMap A L a) :=
  fun f _ _ => chart_power I f n ha

omit [IsDomain A] in
theorem exceptional_regular {I : Ideal A} {n : ℕ} {z : L} (h : exceptionalOrder I n z) :
    onCharts I z := by
  intro f hf hf'
  have he : algebraMap A L f ≠ 0 := fun e => hf' (IsFractionRing.to_map_eq_zero_iff.mp e)
  have hm := mul_mem (h f hf hf') (pow_mem ((reesChart I f L).algebraMap_mem f) n)
  rwa [div_mul_cancel₀ z (pow_ne_zero _ he)] at hm

omit [IsDomain A] in
theorem pullback_clear {I : Ideal A} {n : ℕ} {a : A}
    (h : exceptionalOrder I n (algebraMap A L a)) (f : A) (hf : f ∈ I) (hf' : f ≠ 0) :
    ∃ r, f^r * a ∈ I^(r+n) := by
  have he : algebraMap A L f ≠ 0 := fun e => hf' (IsFractionRing.to_map_eq_zero_iff.mp e)
  obtain ⟨r,b,hb,e⟩ := chart_fraction I f hf hf' (h f hf hf')
  have e' : f^r * a = b * f^n := by
    apply IsFractionRing.injective A L
    rw [map_mul,map_mul,map_pow,map_pow,← e,mul_comm _ (algebraMap A L a),
      mul_right_comm (_ / _),div_mul_cancel₀ _ (pow_ne_zero _ he)]
  exact ⟨r,by rw [e',pow_add]; exact Ideal.mul_mem_mul hb (Ideal.pow_mem_pow hf n)⟩

variable (T : Frame K A) (p : A →ₐ[K] K)

omit [IsDomain A] in
theorem parameter_nonzero : centerFun p T.y ≠ 0 := by
  intro h
  have e := chart_parameter T p 0
  rw [h,map_zero] at e
  exact PowerSeries.X_ne_zero e.symm

omit [IsDomain A] in
theorem exceptional_ideal_iff (he : cotangentIdentity T p) (n : ℕ) (a : A) :
    exceptionalOrder (atPoint p) n (algebraMap A L a) ↔ a ∈ atPoint p ^ n := by
  refine ⟨fun h => ?_,ideal_exceptional _⟩
  obtain ⟨r,hr⟩ := pullback_clear h _ (center_mem p T.y) (parameter_nonzero T p)
  exact exceptional_cancel T p he n r hr

theorem exceptional_descent [IsNoetherianRing A] [IsIntegrallyClosed A]
    (he : cotangentIdentity T p) (n : ℕ) (z : L) :
    exceptionalOrder (atPoint p) n z ↔ ∃ a ∈ atPoint p ^ n, algebraMap A L a = z := by
  constructor
  · intro hz
    have hne : atPoint p ≠ ⊥ := by
      intro e
      have h := center_mem p T.y
      rw [e,Submodule.mem_bot] at h
      exact parameter_nonzero T p h
    obtain ⟨a,rfl⟩ := chart_descend (atPoint p) z hne (exceptional_regular hz)
    exact ⟨a,(exceptional_ideal_iff (L := L) T p he n a).mp hz,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ideal_exceptional _ ha
end
end BiranII
