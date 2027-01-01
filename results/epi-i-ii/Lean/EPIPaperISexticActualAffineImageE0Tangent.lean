import EPIPaperISexticActualAffineImageBranchJet

/-! The reciprocal-quartic equations themselves force independent
first-order images at the same actual affine E0 point in characteristic 0.
No marked global Q or ordinary-node claim. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

private theorem affineJetB_scale (a : K) (u : IsUnit a) :
    actualAffineImageJetCoefficient K a u 0 * a^3 = a*(4*a^5-1) := by
  rw [actualAffineImageJetCoefficient_B K a u]
  calc
    _ = a*(4*a^5-(a*a⁻¹)^2) := by ring
    _ = _ := by rw [mul_inv_cancel₀ u.ne_zero, one_pow]

private theorem affineJetC_scale (a : K) (u : IsUnit a) :
    actualAffineImageJetCoefficient K a u 1 * a^3 = 267*a^5-2 := by
  rw [actualAffineImageJetCoefficient_C K a u]
  calc
    _ = 267*a^5-2*(a*a⁻¹)^3 := by ring
    _ = _ := by rw [mul_inv_cancel₀ u.ne_zero, one_pow, mul_one]

private def actualReciprocalCross (r : K) : K :=
  (4-PaperISexticLift.U r)*(267*r^5-2*PaperISexticLift.U r) -
    r*(4*r^5-PaperISexticLift.U r)*(267-2*PaperISexticLift.U r)

private def actualReciprocalLinear (r : K) : K := 7656*(r^2+1)+7739*r

private theorem actualReciprocalCross_identity (r : K) :
    actualReciprocalCross K r =
      r*(r-1)*((8*(r^2+1)^2+443*r*(r^2+1)+38707*r^2)*PaperISexticLift.quartic r
        + 445*r^3*actualReciprocalLinear K r) := by
  unfold actualReciprocalCross actualReciprocalLinear PaperISexticLift.U PaperISexticLift.quartic
  ring

private theorem actualReciprocalLinear_identity (r : K) :
    58614336*PaperISexticLift.quartic r =
      actualReciprocalLinear K r*(7656*(r^2+1)-673811*r)-2052575*r^2 := by
  unfold actualReciprocalLinear PaperISexticLift.quartic
  ring

private theorem actualReciprocalCross_ne_zero [CharZero K] (r : K) (hr : r ≠ 0)
    (hq : PaperISexticLift.quartic r = 0) : actualReciprocalCross K r ≠ 0 := by
  have hr1 : r ≠ 1 := by
    intro e
    rw [e] at hq
    norm_num [PaperISexticLift.quartic] at hq
  have hL : actualReciprocalLinear K r ≠ 0 := by
    intro hz
    have hx := actualReciprocalLinear_identity K r
    rw [hq, mul_zero, hz, zero_mul, zero_sub] at hx
    have hprod : (2052575 : K)*r^2 = 0 := neg_eq_zero.mp hx.symm
    exact (mul_ne_zero (by norm_num : (2052575 : K) ≠ 0) (pow_ne_zero 2 hr)) hprod
  rw [actualReciprocalCross_identity K r, hq, mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero hr (sub_ne_zero.mpr hr1))
    (mul_ne_zero (mul_ne_zero (by norm_num : (445 : K) ≠ 0) (pow_ne_zero 3 hr)) hL)

private theorem actualAffineImageE0_tangent_scale (a r : K) (u : IsUnit a)
    (v : IsUnit (r*a)) (h : a^5 * PaperISexticLift.U r = 1) :
    (actualAffineImageJetCoefficient K a u 0 * actualAffineImageJetCoefficient K (r*a) v 1 -
      actualAffineImageJetCoefficient K (r*a) v 0 * actualAffineImageJetCoefficient K a u 1) *
      (a^3*(r*a)^3*(PaperISexticLift.U r)^2) = a * actualReciprocalCross K r := by
  let w := PaperISexticLift.U r
  change a^5*w = 1 at h
  have hB0 : (4*a^5-1)*w = 4-w := by
    calc
      _ = 4*(a^5*w)-w := by ring
      _ = _ := by rw [h, mul_one]
  have hC0 : (267*a^5-2)*w = 267-2*w := by
    calc
      _ = 267*(a^5*w)-2*w := by ring
      _ = _ := by rw [h, mul_one]
  have hB1 : (4*(r*a)^5-1)*w = 4*r^5-w := by
    rw [mul_pow]
    calc
      _ = 4*r^5*(a^5*w)-w := by ring
      _ = _ := by rw [h, mul_one]
  have hC1 : (267*(r*a)^5-2)*w = 267*r^5-2*w := by
    rw [mul_pow]
    calc
      _ = 267*r^5*(a^5*w)-2*w := by ring
      _ = _ := by rw [h, mul_one]
  let B₀ := actualAffineImageJetCoefficient K a u 0
  let C₀ := actualAffineImageJetCoefficient K a u 1
  let B₁ := actualAffineImageJetCoefficient K (r*a) v 0
  let C₁ := actualAffineImageJetCoefficient K (r*a) v 1
  have hb0 : (B₀*a^3)*w = a*(4-w) := by
    rw [show B₀*a^3 = a*(4*a^5-1) from affineJetB_scale K a u, mul_assoc, hB0]
  have hc0 : (C₀*a^3)*w = 267-2*w := by
    rw [show C₀*a^3 = 267*a^5-2 from affineJetC_scale K a u, hC0]
  have hb1 : (B₁*(r*a)^3)*w = (r*a)*(4*r^5-w) := by
    rw [show B₁*(r*a)^3 = (r*a)*(4*(r*a)^5-1) from affineJetB_scale K (r*a) v,
      mul_assoc, hB1]
  have hc1 : (C₁*(r*a)^3)*w = 267*r^5-2*w := by
    rw [show C₁*(r*a)^3 = 267*(r*a)^5-2 from affineJetC_scale K (r*a) v, hC1]
  change (B₀*C₁-B₁*C₀)*(a^3*(r*a)^3*w^2) = a * actualReciprocalCross K r
  calc
    _ = ((B₀*a^3)*w)*((C₁*(r*a)^3)*w)-((B₁*(r*a)^3)*w)*((C₀*a^3)*w) := by ring
    _ = a*(4-w)*(267*r^5-2*w)-(r*a)*(4*r^5-w)*(267-2*w) := by
      rw [hb0, hc1, hb1, hc0]
    _ = _ := by
      change _ = a*((4-w)*(267*r^5-2*w)-r*(4*r^5-w)*(267-2*w))
      ring

/-- Determinant of the two *actual dual-arrow* tangent images, not just
formal coordinate-polynomial derivatives considered in isolation. -/
theorem actualAffineImageE0_tangentDet_nonzero [CharZero K] (a r : K)
    (u : IsUnit a) (v : IsUnit (r*a)) (ha : a^5 * PaperISexticLift.U r = 1)
    (hr : PaperISexticLift.quartic r = 0) :
    actualAffineImageJetCoefficient K a u 0 * actualAffineImageJetCoefficient K (r*a) v 1 -
      actualAffineImageJetCoefficient K (r*a) v 0 * actualAffineImageJetCoefficient K a u 1 ≠ 0 := by
  have hr0 : r ≠ 0 := by
    intro e
    have hv := v.ne_zero
    rw [e, zero_mul] at hv
    exact hv rfl
  intro hzero
  have he := actualAffineImageE0_tangent_scale K a r u v ha
  rw [hzero, zero_mul] at he
  exact (mul_ne_zero u.ne_zero (actualReciprocalCross_ne_zero K r hr0 hr)) he.symm

/-- Both first-order images are over the same verified affine K-point,
and their two coordinate vectors have nonzero determinant. -/
theorem actualAffineImageE0_commonPoint_tangentDet [CharZero K] (a r : K)
    (u : IsUnit a) (v : IsUnit (r*a)) (ha : a^5 * PaperISexticLift.U r = 1)
    (hr : PaperISexticLift.quartic r = 0) :
    (TrivSqZeroExt.fstHom K K K).toRingHom.comp (actualAffineImageParamJet K a u) =
      (TrivSqZeroExt.fstHom K K K).toRingHom.comp (actualAffineImageParamJet K (r*a) v) ∧
    actualAffineImageJetCoefficient K a u 0 * actualAffineImageJetCoefficient K (r*a) v 1 -
      actualAffineImageJetCoefficient K (r*a) v 0 * actualAffineImageJetCoefficient K a u 1 ≠ 0 :=
  ⟨(actualAffineImageParamJet_reduce K a u).trans
    ((actualSameLiftAffineImage_read_eq K a r u v ha hr).trans
      (actualAffineImageParamJet_reduce K (r*a) v).symm),
    actualAffineImageE0_tangentDet_nonzero K a r u v ha hr⟩

end EPIPaperISexticProj
