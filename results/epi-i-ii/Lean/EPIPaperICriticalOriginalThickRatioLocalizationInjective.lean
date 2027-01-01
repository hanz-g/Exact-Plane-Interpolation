import EPIPaperICriticalOriginalThickLaurentLeftMap

/-! Localizing the actual thick polynomial chart at the transverse ratio
does not identify two distinct classes. The exceptional coordinate itself
may be nilpotent; the argument uses different coordinate supports. -/
namespace EPIPaperI.CriticalOriginalThickRatioLocalizationInjective
open MvPolynomial AlgebraicGeometry
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open EPIPaperI.CriticalProjectiveCoordinatePowerDivisibility
open EPIPaperI.CriticalOriginalThickLaurentLeftMap

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem original_thick_ratio_localization_injective (m : ℕ) :
    Function.Injective (originalThickLaurentCoeffMap k m).hom := by
  let I := (exceptionalModelIdeal k) ^ m
  let Q := originalThickCutPolynomialRing k m
  let z : Q := thickRatioClass k m
  intro u v h
  have hs : (Localization.mk u (1 : Submonoid.powers z) : Localization.Away z) =
      Localization.mk v (1 : Submonoid.powers z) :=
    (original_away_coefficient_fraction Q z u).symm.trans
      (h.trans (original_away_coefficient_fraction Q z v))
  obtain ⟨⟨_, b, rfl⟩, he⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp hs)
  simp only [Submonoid.coe_one, one_mul] at he
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective v
  change z ^ b * Ideal.Quotient.mk I P = z ^ b * Ideal.Quotient.mk I F at he
  have hzero : Ideal.Quotient.mk I ((X (1 : Fin 2)) ^ b * (P - F)) = 0 := by
    rw [map_mul, map_pow, map_sub]
    change z ^ b * (Ideal.Quotient.mk I P - Ideal.Quotient.mk I F) = 0
    rw [mul_sub, he, sub_self]
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  change (X (1 : Fin 2)) ^ b * (P - F) ∈ (Ideal.span ({X (0 : Fin 2)} : Set (Plane k))) ^ m at hmem
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  have hdiv := coordinate_power_dvd_other_pow_mul (by decide : (0 : Fin 2) ≠ 1) m b (P - F) hmem
  have hPF : P - F ∈ I := by
    change P - F ∈ (Ideal.span ({X (0 : Fin 2)} : Set (Plane k))) ^ m
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hPF

end
end EPIPaperI.CriticalOriginalThickRatioLocalizationInjective
