import BiranIIBinomial
import BiranIITaylor
import Mathlib.RingTheory.Ideal.Operations

/-! Vanishing in a power of the maximal ideal forces vanishing of all
    earlier coefficients in the formal directional chart. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

def atPoint (p : A →ₐ[K] K) : Ideal A := RingHom.ker p.toRingHom

theorem mem_atPoint (p : A →ₐ[K] K) {a : A} : a ∈ atPoint p ↔ p a = 0 := Iff.rfl

theorem arc_divisibility (p : A →ₐ[K] K) (σ : A →ₐ[K] PowerSeries K)
    (hs : ∀ a, PowerSeries.coeff 0 (σ a) = p a) (r : ℕ) {a : A} (ha : a ∈ atPoint p ^ r) :
    PowerSeries.X ^ r ∣ σ a := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b hb c hc
      rw [map_mul,pow_succ]
      apply mul_dvd_mul (ih hb)
      rw [PowerSeries.X_dvd_iff,← PowerSeries.coeff_zero_eq_constantCoeff_apply,hs]
      exact (mem_atPoint p).mp hc
    · intro b c hb hc
      rw [map_add]
      exact dvd_add hb hc

variable [CharZero K] (T : Frame K A) (p : A →ₐ[K] K)

theorem chart_origin (q : K × K) (a : A) :
    PowerSeries.coeff 0 (chartMove T p q a) = p a := by
  simp [chartMove,exp_coeff]

theorem ideal_taylor {r : ℕ} {a : A} (ha : a ∈ atPoint p ^ r) (j : ℕ) (hj : j < r) :
    chartTaylor T p j a = 0 := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  apply (hom_zero_iff _).mpr
  intro q
  rw [← chart_binomial]
  exact PowerSeries.X_pow_dvd_iff.mp
    (arc_divisibility p (chartMove T p q) (chart_origin T p q) r ha) j hj

end
end BiranII
