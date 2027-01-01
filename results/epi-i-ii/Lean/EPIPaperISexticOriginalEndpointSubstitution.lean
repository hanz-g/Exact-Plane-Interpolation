import EPIPaperISexticOriginalProjectiveIdeal

/-! Exact restrictions of the original binary forms at the two original
preimages of the line Y₀=0. Nothing here asserts nodality or fiber size. -/
noncomputable section

namespace EPIPaperISexticProj
universe u
variable (K : Type u) [Field K]

def literalEndpointPowerIdeal (n : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {Polynomial.X ^ n}

abbrev literalEndpointTruncation (n : ℕ) := Polynomial K ⧸ literalEndpointPowerIdeal K n

abbrev literalEndpointTruncate (n : ℕ) : Polynomial K →+* literalEndpointTruncation K n :=
  Ideal.Quotient.mk (literalEndpointPowerIdeal K n)

def literalEndpointParameter (e : Fin 2) : Poly K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = e then Polynomial.X else 1)

def literalEndpointLeftCoords (i : Fin 3) : Polynomial K :=
  if i = 0 then 0 else if i = 1 then Polynomial.X else 1

def literalEndpointRightCoords (i : Fin 3) : Polynomial K :=
  if i = 0 then 0 else if i = 1 then 1 else Polynomial.C 89 * Polynomial.X

private theorem truncate_pow_zero (n m : ℕ) (h : n ≤ m) :
    literalEndpointTruncate K n (Polynomial.X ^ m) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ h)

@[simp] private theorem endpoint_left_X :
    literalEndpointParameter K 0 (coordX K) = Polynomial.X := by
  rw [literalEndpointParameter, coordX, MvPolynomial.eval₂Hom_X', ite_eq_left rfl]

@[simp] private theorem endpoint_left_Z :
    literalEndpointParameter K 0 (coordZ K) = 1 := by
  rw [literalEndpointParameter, coordZ, MvPolynomial.eval₂Hom_X',
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

@[simp] private theorem endpoint_right_X :
    literalEndpointParameter K 1 (coordX K) = 1 := by
  rw [literalEndpointParameter, coordX, MvPolynomial.eval₂Hom_X',
    ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]

@[simp] private theorem endpoint_right_Z :
    literalEndpointParameter K 1 (coordZ K) = Polynomial.X := by
  rw [literalEndpointParameter, coordZ, MvPolynomial.eval₂Hom_X', ite_eq_left rfl]

@[simp] private theorem endpoint_C (e : Fin 2) (a : K) :
    literalEndpointParameter K e (MvPolynomial.C a) = Polynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem left_forms (i : Fin 3) :
    literalEndpointTruncate K 2 (literalEndpointParameter K 0 (forms K i)) =
      literalEndpointTruncate K 2 (literalEndpointLeftCoords K i) := by
  rcases ((show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i) with rfl | rfl | rfl
  · change literalEndpointTruncate K 2 (literalEndpointParameter K 0 (formA K)) =
      literalEndpointTruncate K 2 0
    have h : literalEndpointParameter K 0 (formA K) = Polynomial.X^2 := by simp [formA]
    rw [h, truncate_pow_zero K 2 2 le_rfl, map_zero]
  · change literalEndpointTruncate K 2 (literalEndpointParameter K 0 (formB K)) =
      literalEndpointTruncate K 2 Polynomial.X
    have h : literalEndpointParameter K 0 (formB K) = Polynomial.X^6 + Polynomial.X := by
      simp [formB]
    rw [h, map_add, truncate_pow_zero K 2 6 (by decide), zero_add]
  · change literalEndpointTruncate K 2 (literalEndpointParameter K 0 (formC K)) =
      literalEndpointTruncate K 2 1
    have h : literalEndpointParameter K 0 (formC K) = Polynomial.C 89 * Polynomial.X^5 + 1 := by
      simp [formC]
    rw [h, map_add, map_mul, truncate_pow_zero K 2 5 (by decide), mul_zero, zero_add]

private theorem right_forms (i : Fin 3) :
    literalEndpointTruncate K 4 (literalEndpointParameter K 1 (forms K i)) =
      literalEndpointTruncate K 4 (literalEndpointRightCoords K i) := by
  rcases ((show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i) with rfl | rfl | rfl
  · change literalEndpointTruncate K 4 (literalEndpointParameter K 1 (formA K)) =
      literalEndpointTruncate K 4 0
    have h : literalEndpointParameter K 1 (formA K) = Polynomial.X^4 := by simp [formA]
    rw [h, truncate_pow_zero K 4 4 le_rfl, map_zero]
  · change literalEndpointTruncate K 4 (literalEndpointParameter K 1 (formB K)) =
      literalEndpointTruncate K 4 1
    have h : literalEndpointParameter K 1 (formB K) = 1 + Polynomial.X^5 := by simp [formB]
    rw [h, map_add, truncate_pow_zero K 4 5 (by decide), add_zero]
  · change literalEndpointTruncate K 4 (literalEndpointParameter K 1 (formC K)) =
      literalEndpointTruncate K 4 (Polynomial.C 89 * Polynomial.X)
    have h : literalEndpointParameter K 1 (formC K) = Polynomial.C 89 * Polynomial.X + Polynomial.X^6 := by
      simp [formC]
    rw [h, map_add, truncate_pow_zero K 4 6 (by decide), add_zero]

theorem literalSextic_endpointLeft_substitution :
    (literalEndpointTruncate K 2).comp ((literalEndpointParameter K 0).comp (literalSexticSubstitution K)) =
    (literalEndpointTruncate K 2).comp (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointLeftCoords K)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, literalSexticSubstitution, literalEndpointParameter, MvPolynomial.eval₂Hom_C]
  · intro i
    change literalEndpointTruncate K 2 (literalEndpointParameter K 0
        (literalSexticSubstitution K (planeY K i))) =
      literalEndpointTruncate K 2 (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointLeftCoords K) (MvPolynomial.X i))
    rw [literalSexticSubstitution_Y, MvPolynomial.eval₂Hom_X']
    exact left_forms K i

theorem literalSextic_endpointRight_substitution :
    (literalEndpointTruncate K 4).comp ((literalEndpointParameter K 1).comp (literalSexticSubstitution K)) =
    (literalEndpointTruncate K 4).comp (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointRightCoords K)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, literalSexticSubstitution, literalEndpointParameter, MvPolynomial.eval₂Hom_C]
  · intro i
    change literalEndpointTruncate K 4 (literalEndpointParameter K 1
        (literalSexticSubstitution K (planeY K i))) =
      literalEndpointTruncate K 4 (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointRightCoords K) (MvPolynomial.X i))
    rw [literalSexticSubstitution_Y, MvPolynomial.eval₂Hom_X']
    exact right_forms K i

theorem literalSextic_endpointLeft_divisibility (q : SexticPlanePoly K)
    (hq : q ∈ literalSexticProjectiveIdeal K) :
    Polynomial.X^2 ∣ MvPolynomial.eval₂Hom Polynomial.C (literalEndpointLeftCoords K) q := by
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ((literalEndpointTruncate K 2).comp (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointLeftCoords K))) q = 0
  rw [← literalSextic_endpointLeft_substitution K]
  simp only [RingHom.comp_apply, show literalSexticSubstitution K q = 0 from hq, map_zero]

theorem literalSextic_endpointRight_divisibility (q : SexticPlanePoly K)
    (hq : q ∈ literalSexticProjectiveIdeal K) :
    Polynomial.X^4 ∣ MvPolynomial.eval₂Hom Polynomial.C (literalEndpointRightCoords K) q := by
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ((literalEndpointTruncate K 4).comp (MvPolynomial.eval₂Hom Polynomial.C (literalEndpointRightCoords K))) q = 0
  rw [← literalSextic_endpointRight_substitution K]
  simp only [RingHom.comp_apply, show literalSexticSubstitution K q = 0 from hq, map_zero]

end EPIPaperISexticProj
