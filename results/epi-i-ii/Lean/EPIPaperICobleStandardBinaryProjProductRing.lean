import EPIPaperICobleStandardBinaryProjAtlas

/-! Exact algebra of the two actual product-coordinate restrictions of the
standard binary polynomial Proj. The reciprocal ratios live in the same
ring, with the same coefficient map. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (D : Type u) [CommRing D]

private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) D
private abbrev V (i : Fin 2) : MvPolynomial (Fin 2) D := MvPolynomial.X i

abbrev standardBinaryProductRing :=
  Away (G D) (V D 0 * V D 1)

abbrev standardBinaryProductLeft : Away (G D) (V D 0) →+* standardBinaryProductRing D :=
  awayMap (G D) (standardBinaryVar_mem D 1) (rfl : V D 0 * V D 1 = V D 0 * V D 1)

abbrev standardBinaryProductRight : Away (G D) (V D 1) →+* standardBinaryProductRing D :=
  awayMap (G D) (standardBinaryVar_mem D 0) (mul_comm (V D 0) (V D 1))

theorem standardBinaryProductLeft_coeff (d : D) :
    standardBinaryProductLeft D (algebraMap D (Away (G D) (V D 0)) d) =
      algebraMap D (standardBinaryProductRing D) d := by
  let a : G D 0 := algebraMap D (G D 0) d
  change standardBinaryProductLeft D (fromZeroRingHom (G D) _ a) =
    fromZeroRingHom (G D) _ a
  exact awayMap_fromZeroRingHom (G D) (standardBinaryVar_mem D 1) rfl a

theorem standardBinaryProductRight_coeff (d : D) :
    standardBinaryProductRight D (algebraMap D (Away (G D) (V D 1)) d) =
      algebraMap D (standardBinaryProductRing D) d := by
  let a : G D 0 := algebraMap D (G D 0) d
  change standardBinaryProductRight D (fromZeroRingHom (G D) _ a) =
    fromZeroRingHom (G D) _ a
  exact awayMap_fromZeroRingHom (G D) (standardBinaryVar_mem D 0)
    (mul_comm (V D 0) (V D 1)) a

theorem standardBinaryProduct_ratios_mul :
    standardBinaryProductLeft D (TauCeti.MvPolynomial.awayXRatio (R := D) (0 : Fin 2) 1) *
      standardBinaryProductRight D (TauCeti.MvPolynomial.awayXRatio (R := D) (1 : Fin 2) 0) =
      1 := by
  apply HomogeneousLocalization.val_injective
  simp only [standardBinaryProductLeft, standardBinaryProductRight,
    HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
    TauCeti.MvPolynomial.awayXRatio_def, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one, pow_one]
  ring

/-- The product ring is the actual localization of the first chart at the ratio. -/
theorem standardBinaryProduct_isLocalization :
    letI := (standardBinaryProductLeft D).toAlgebra
    IsLocalization.Away (TauCeti.MvPolynomial.awayXRatio (R := D) (0 : Fin 2) 1)
      (standardBinaryProductRing D) := by
  let := (standardBinaryProductLeft D).toAlgebra
  have h := HomogeneousLocalization.Away.isLocalization_mul
    (standardBinaryVar_mem D 0) (standardBinaryVar_mem D 1)
    (rfl : V D 0 * V D 1 = V D 0 * V D 1) (by decide : (1 : ℕ) ≠ 0)
  rw [TauCeti.MvPolynomial.isLocalizationElem_X (R := D) (0 : Fin 2) 1] at h
  exact h

end EPIPaperI.CobleSecondBlowupChart
