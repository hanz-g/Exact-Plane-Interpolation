import BiranIIResidueFamily
import Mathlib.RingTheory.Smooth.Basic

/-! The square-zero lifting property used by the affine calculation
is exactly Mathlib's formal smoothness, with the same universe for
the base and coordinate rings. No characteristic hypothesis. -/
namespace BiranII
universe u
variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]

theorem mv_smooth_iff : smoothLift K A ↔ Algebra.FormallySmooth K A := by
  constructor
  · intro lift
    apply Algebra.FormallySmooth.of_comp_surjective
    intro B _ _ I hI p
    have sq : ∀ b c : B, (Ideal.Quotient.mkₐ K I) b = 0 →
        (Ideal.Quotient.mkₐ K I) c = 0 → b*c = 0 := by
      intro b c hb hc
      have hb' : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hb
      have hc' : c ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hc
      rw [← Ideal.mem_bot, ← hI, pow_two]
      exact Ideal.mul_mem_mul hb' hc'
    obtain ⟨f,hf⟩ := lift (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ_surjective K I) sq p
    exact ⟨f,AlgHom.ext hf⟩
  · intro smooth
    let _ := smooth
    intro B C _ _ _ _ π onto sq p
    have nil : IsNilpotent (RingHom.ker (π : B →+* C)) := by
      refine ⟨2,?_⟩
      rw [pow_two]
      change _ = (⊥ : Ideal B)
      apply le_antisymm _ bot_le
      apply Ideal.mul_le.mpr
      intro b hb c hc
      exact Ideal.mem_bot.mpr (sq b c (RingHom.mem_ker.mp hb) (RingHom.mem_ker.mp hc))
    exact ⟨Algebra.FormallySmooth.liftOfSurjective p π onto nil,
      Algebra.FormallySmooth.liftOfSurjective_apply p π onto nil⟩

end BiranII
