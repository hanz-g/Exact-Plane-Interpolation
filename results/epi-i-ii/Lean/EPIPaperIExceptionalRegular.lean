import EPIPaperIJetStrictTransform
import EPI.PlaneBlowupCone

/-! The radial parameter is regular on either strict transform,
including at exceptional points. This uses exact multiplicity,
with no separate transversality assumption at the marked point. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open EPIOneMarkedRees EPI.PolynomialJet PlaneBlowup MvPolynomial EPI.Leading
variable {K : Type*} [Field K] [Infinite K]
variable {z : K × K} {i : Fin 2} {m : ℕ} {g : R K}

theorem ray_detect (h : g.IsHomogeneous m)
    (zero : ∀ t : K, eval (ray i t) g = 0) : g = 0 := by
  have e : X i * g = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero,map_mul,eval_X]
    by_cases l : x i = 0
    · rw [l,zero_mul]
    have u : x = x i • ray i (x i.rev / x i) := by
      funext j
      rw [Pi.smul_apply,smul_eq_mul]
      by_cases t : j = i
      · rw [t,ray_eq,mul_one]
      have : j = i.rev := by fin_cases i <;> fin_cases j <;> first | rfl | exact (t rfl).elim
      rw [this,ray_rev,mul_div_cancel₀ _ l]
    have : eval x g = 0 := by
      conv_lhs => rw [u]
      rw [h.eval_smul,zero,mul_zero]
    rw [this,mul_zero]
  exact (mul_eq_zero.mp e).resolve_left (X_ne_zero _)

theorem strict_misses_axis (h : ExactOrder z g m) (i : Fin 2) :
    ¬ X 0 ∣ strict z i m g := by
  rintro ⟨b,e⟩
  apply h.initial
  apply ray_detect (i := i) (homogeneousComponent_isHomogeneous _ _)
  intro t
  have y := exceptional_value (w₀ := ![0,t]) i h.1 rfl
  rw [e,map_mul,eval_X,show (![0,t] : Fin 2 → K) 0 = 0 from rfl,zero_mul] at y
  exact y.symm

theorem strict_coprime_axis (h : ExactOrder z g m) (i : Fin 2) :
    IsRelPrime (strict z i m g) (X 0) :=
  ((prime_X : Prime (X 0 : R K)).irreducible.isRelPrime_iff_not_dvd.mpr (strict_misses_axis h i)).symm

theorem strict_axis_regular (h : ExactOrder z g m) (i : Fin 2) (n : ℕ) (u : R K)
    (d : strict z i m g ∣ X 0 ^ n * u) : strict z i m g ∣ u :=
  (strict_coprime_axis h i).pow_right.dvd_of_dvd_mul_left d

end
end EPI.Incidence.Coble.TwoWeights
