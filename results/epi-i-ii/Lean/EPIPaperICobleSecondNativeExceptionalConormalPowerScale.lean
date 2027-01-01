import EPIPaperISexticOriginalCobleDVRSecondActualWConormalRatioTransition

/-! A common scalar modulo the square of the original centre changes the
actual ideal-power basis by that scalar to the corresponding power.
This concerns the base-changed native ideal module, not the zero image
of a positive exceptional power in the quotient ring. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open BiranII TensorProduct
open scoped TensorProduct
universe u

variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

abbrev nativeExceptionalOverviewCoefficient :
    A →+* (reesOverlap I t s ⧸ nativeExceptionalOverlapIdeal I t s) :=
  (nativeExceptionalOverlapLeft I t s).comp
    ((nativeExceptionalChartBase I t).comp (Ideal.Quotient.mk I))

theorem nativeExceptionalOverlap_ratio_eq_of_conormal_scale (a : A)
    (h : s.val - a * t.val ∈ I ^ 2) :
    nativeExceptionalOverlapRatio I t s = nativeExceptionalOverviewCoefficient I t s a := by
  have h₀ : s.val - (0 * s.val + a * t.val) ∈ I ^ 2 := by
    simpa only [zero_mul,zero_add] using h
  have hr := nativeExceptional_ratio_changes_by_conormal_affine_transition I t s s 0 a h₀
  simp only [map_zero, zero_mul, zero_add] at hr
  have he : nativeExceptionalOverlapLeft I t s
      (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) =
      nativeExceptionalOverlapRatio I t s :=
    by
      unfold nativeExceptionalOverlapLeft nativeExceptionalChartQuotient nativeExceptionalOverlapRatio
      rw [Ideal.quotientMap_mk]
  exact he.symm.trans (congrArg (nativeExceptionalOverlapLeft I t s) hr)

theorem nativeExceptional_power_transition_of_conormal_scale (a : A) (n : ℕ)
    (h : s.val - a * t.val ∈ I ^ 2) :
    let R := reesOverlap I t s
    let C := R ⧸ nativeExceptionalOverlapIdeal I t s
    let a' := nativeExceptionalOverviewCoefficient I t s a
    IsUnit (a'^n) ∧
      ((1 : C) ⊗ₜ[R] nativeOverlapPowerRightGenerator I t s n) =
        a'^n • ((1 : C) ⊗ₜ[R] nativeOverlapPowerLeftGenerator I t s n) := by
  let R := reesOverlap I t s
  let C := R ⧸ nativeExceptionalOverlapIdeal I t s
  have hp := nativeExceptionalPower_baseChangeTransition I t s n
  change IsUnit ((nativeExceptionalOverlapRatio I t s)^n) ∧
      ((1 : C) ⊗ₜ[R] nativeOverlapPowerRightGenerator I t s n) =
        (nativeExceptionalOverlapRatio I t s)^n • ((1 : C) ⊗ₜ[R] nativeOverlapPowerLeftGenerator I t s n) at hp
  rw [nativeExceptionalOverlap_ratio_eq_of_conormal_scale I t s a h] at hp
  exact hp

/-- In the same exceptional module, conormal scaling by a square
gives the literal horizontal factor y^(2q) for the negative W twist. -/
theorem nativeExceptional_power_transition_of_conormal_square_scale (y : A) (q : ℕ)
    (h : s.val - y^2 * t.val ∈ I ^ 2) :
    let R := reesOverlap I t s
    let C := R ⧸ nativeExceptionalOverlapIdeal I t s
    let y' := nativeExceptionalOverviewCoefficient I t s y
    IsUnit (y'^(2*q)) ∧
      ((1 : C) ⊗ₜ[R] nativeOverlapPowerRightGenerator I t s q) =
        y'^(2*q) • ((1 : C) ⊗ₜ[R] nativeOverlapPowerLeftGenerator I t s q) := by
  let R := reesOverlap I t s
  let C := R ⧸ nativeExceptionalOverlapIdeal I t s
  let k := nativeExceptionalOverviewCoefficient I t s
  have hp := nativeExceptional_power_transition_of_conormal_scale I t s (y^2) q h
  change IsUnit ((k (y^2))^q) ∧
      ((1 : C) ⊗ₜ[R] nativeOverlapPowerRightGenerator I t s q) =
        (k (y^2))^q • ((1 : C) ⊗ₜ[R] nativeOverlapPowerLeftGenerator I t s q) at hp
  rw [map_pow, ← pow_mul] at hp
  exact hp

end EPIPaperI.CobleSecondBlowupChart
