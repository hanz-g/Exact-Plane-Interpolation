import EPIPaperISexticOriginalProjectiveIdeal
import EPIPaperISexticAffineImageSpec
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual affine image ring is the homogeneous-numerator subring inside the ordinary
localization of the actual homogeneous quotient at Y₀. No abstract chart or second substitution
is introduced. This file does not identify a global Proj. -/
noncomputable section

namespace EPIPaperISexticProj
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev LiteralY0OrdQuot := Localization.Away (literalSexticY0Bar K)

private abbrev qOrd : SexticLiteralQuot K →+* LiteralY0OrdQuot K :=
  algebraMap (SexticLiteralQuot K) (LiteralY0OrdQuot K)

def literalY0QuotientValue : SexticPlanePoly K →+* LiteralY0OrdQuot K :=
  (qOrd K).comp (literalSexticProjectiveQuotient K)

theorem literalY0QuotientDenom : IsUnit (literalY0QuotientValue K (planeY K 0)) := by
  change IsUnit (qOrd K (literalSexticY0Bar K))
  exact IsLocalization.map_units (LiteralY0OrdQuot K)
    (⟨literalSexticY0Bar K, ⟨1, pow_one _⟩⟩ : Submonoid.powers (literalSexticY0Bar K))

def literalY0ToQuotientOrd : Tgt0 K →+* LiteralY0OrdQuot K :=
  Away.lift (planeGrade K) (literalY0QuotientValue K) (literalY0QuotientDenom K)

theorem literalY0ToQuotientOrd_clear (n : ℕ) (p : SexticPlanePoly K)
    (hp : p ∈ planeGrade K (n • 1)) :
    literalY0ToQuotientOrd K (Away.mk (planeGrade K) (planeY_grade K 0) n p hp) *
      (literalY0QuotientValue K (planeY K 0))^n = literalY0QuotientValue K p := by
  let d := (literalY0QuotientDenom K).unit
  have hd : (d : LiteralY0OrdQuot K) = literalY0QuotientValue K (planeY K 0) :=
    IsUnit.unit_spec (literalY0QuotientDenom K)
  have hn : (↑(d^n) : LiteralY0OrdQuot K) = (literalY0QuotientValue K (planeY K 0))^n := by
    rw [Units.val_pow_eq_pow_val, hd]
  rw [literalY0ToQuotientOrd, Away.lift_mk, ← hn]
  change literalY0QuotientValue K p * (↑((d^n)⁻¹) : LiteralY0OrdQuot K) *
      (↑(d^n) : LiteralY0OrdQuot K) = literalY0QuotientValue K p
  rw [mul_assoc, Units.inv_mul, mul_one]

private theorem qOrd_injective : Function.Injective (qOrd K) := by
  intro x y h
  apply sub_eq_zero.mp
  have hz : qOrd K (x-y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers
    (literalSexticY0Bar K)) (LiteralY0OrdQuot K) (x-y)).mp hz
  obtain ⟨s, hs⟩ := m.property
  have hne : (m : SexticLiteralQuot K) ≠ 0 :=
    hs ▸ pow_ne_zero s (literalSexticY0Bar_ne_zero K)
  exact (mul_eq_zero.mp hm).resolve_left hne

private theorem literalY0QuotientValue_eq_zero (p : SexticPlanePoly K) :
    literalY0QuotientValue K p = 0 ↔ literalSexticSubstitution K p = 0 := by
  change qOrd K (literalSexticProjectiveQuotient K p) = 0 ↔ _
  refine Iff.trans ⟨?_, ?_⟩ (literalSexticProjectiveQuotient_eq_zero_iff K p)
  · intro h
    exact qOrd_injective K (h.trans (map_zero (qOrd K)).symm)
  · intro h
    rw [h, map_zero]

/-- The canonical quotient-localization map has exactly the original chart kernel. -/
theorem literalY0ToQuotientOrd_ker :
    RingHom.ker (literalY0ToQuotientOrd K) = RingHom.ker (chartPullback K) := by
  apply Ideal.ext
  intro z
  rw [RingHom.mem_ker, RingHom.mem_ker]
  obtain ⟨n, p, hp, h⟩ := Away.mk_surjective (planeGrade K) (planeY_grade K 0) z
  rw [← h]
  have hclear := literalY0ToQuotientOrd_clear K n p hp
  have hz : literalY0ToQuotientOrd K (Away.mk (planeGrade K) (planeY_grade K 0) n p hp)
      = 0 ↔ literalY0QuotientValue K p = 0 := by
    rw [← hclear]
    exact ((literalY0QuotientDenom K).pow n).mul_left_eq_zero.symm
  exact hz.trans ((literalY0QuotientValue_eq_zero K p).trans
    (chartPullback_Y0_eq_zero_iff K n p hp).symm)

abbrev LiteralY0DegreeZero : Subring (LiteralY0OrdQuot K) :=
  (literalY0ToQuotientOrd K).range

/-- Membership is precisely representation by a homogeneous numerator divided by
a matching power of the *actual* quotient coordinate Y₀. -/
theorem literalY0DegreeZero_iff (z : LiteralY0OrdQuot K) :
    z ∈ LiteralY0DegreeZero K ↔
      ∃ n : ℕ, ∃ p : SexticPlanePoly K, p ∈ planeGrade K (n • 1) ∧
        z * (literalY0QuotientValue K (planeY K 0))^n = literalY0QuotientValue K p := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (planeGrade K) (planeY_grade K 0) x
    exact ⟨n, p, hp, literalY0ToQuotientOrd_clear K n p hp⟩
  · rintro ⟨n, p, hp, h⟩
    refine ⟨Away.mk (planeGrade K) (planeY_grade K 0) n p hp, ?_⟩
    exact ((literalY0QuotientDenom K).pow n).mul_right_cancel
      ((literalY0ToQuotientOrd_clear K n p hp).trans h.symm)

private def writeIntoQuotient : AffPlane K →+* LiteralY0DegreeZero K :=
  (literalY0ToQuotientOrd K).rangeRestrict.comp (planeWrite K).toRingHom

private theorem writeIntoQuotient_ker :
    RingHom.ker (writeIntoQuotient K) = affineImageIdeal K := by
  apply Ideal.ext
  intro p
  rw [RingHom.mem_ker, affineImageIdeal_exact, RingHom.mem_ker]
  have hsub : writeIntoQuotient K p = 0 ↔
      literalY0ToQuotientOrd K (planeWrite K p) = 0 :=
    ⟨fun h => congrArg (fun z : LiteralY0DegreeZero K => (z : LiteralY0OrdQuot K)) h,
      fun h => Subtype.ext h⟩
  have hker : literalY0ToQuotientOrd K (planeWrite K p) = 0 ↔
      chartPullback K (planeWrite K p) = 0 := by
    rw [← RingHom.mem_ker, ← RingHom.mem_ker, literalY0ToQuotientOrd_ker K]
  exact hsub.trans hker

private theorem writeIntoQuotient_surj : Function.Surjective (writeIntoQuotient K) := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  obtain ⟨p, hp⟩ := planeWrite_surjective K x
  refine ⟨p, Subtype.ext ?_⟩
  change literalY0ToQuotientOrd K (planeWrite K p) = (z : LiteralY0OrdQuot K)
  exact (congrArg (literalY0ToQuotientOrd K) hp).trans hx

private theorem writeIntoQuotient_vanish (p : AffPlane K) (hp : p ∈ affineImageIdeal K) :
    writeIntoQuotient K p = 0 :=
  RingHom.mem_ker.mp ((writeIntoQuotient_ker K).ge hp)

private def imageQuotientLift : AffineImageRing K →+* LiteralY0DegreeZero K :=
  Ideal.Quotient.lift (affineImageIdeal K) (writeIntoQuotient K) (writeIntoQuotient_vanish K)

/-- The unchanged affine ring is the degree-zero ring of the actual homogeneous quotient
localized at Y₀, with its original coordinate write map. -/
def literalY0AffineImageEquiv : AffineImageRing K ≃+* LiteralY0DegreeZero K := by
  refine RingEquiv.ofBijective (imageQuotientLift K) ⟨?_, ?_⟩
  · exact RingHom.lift_injective_of_ker_le_ideal (affineImageIdeal K)
      (writeIntoQuotient_vanish K) (writeIntoQuotient_ker K).le
  · intro z
    obtain ⟨p, hp⟩ := writeIntoQuotient_surj K z
    exact ⟨Ideal.Quotient.mk (affineImageIdeal K) p,
      (Ideal.Quotient.lift_mk _ _ _).trans hp⟩

theorem literalY0AffineImageEquiv_mk (p : AffPlane K) :
    ((literalY0AffineImageEquiv K (Ideal.Quotient.mk (affineImageIdeal K) p) :
      LiteralY0DegreeZero K) : LiteralY0OrdQuot K) =
      literalY0ToQuotientOrd K (planeWrite K p) := by
  have h : imageQuotientLift K (Ideal.Quotient.mk (affineImageIdeal K) p) =
      writeIntoQuotient K p := Ideal.Quotient.lift_mk _ _ _
  exact congrArg (fun z : LiteralY0DegreeZero K => (z : LiteralY0OrdQuot K)) h

theorem literalY0AffineImageEquiv_coordinate (j : Fin 2) :
    ((literalY0AffineImageEquiv K (Ideal.Quotient.mk (affineImageIdeal K)
      (MvPolynomial.X j)) : LiteralY0DegreeZero K) : LiteralY0OrdQuot K) =
        literalY0ToQuotientOrd K (planeRatio K j.succ) := by
  rw [literalY0AffineImageEquiv_mk, planeWrite, MvPolynomial.aeval_X]

/-- The original affine factor, upon transport through this exact equivalence, remains the
pullback on all target degree-zero fractions. -/
theorem literalY0AffineImageEquiv_factor :
    ((actualImageFactorRing K).comp (literalY0AffineImageEquiv K).symm.toRingHom).comp
      (literalY0ToQuotientOrd K).rangeRestrict = chartPullback K := by
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := planeWrite_surjective K z
  have h : literalY0AffineImageEquiv K (Ideal.Quotient.mk (affineImageIdeal K) p) =
      (literalY0ToQuotientOrd K).rangeRestrict (planeWrite K p) :=
    Subtype.ext (literalY0AffineImageEquiv_mk K p)
  change actualImageFactorRing K ((literalY0AffineImageEquiv K).symm
    ((literalY0ToQuotientOrd K).rangeRestrict (planeWrite K p))) =
      chartPullback K (planeWrite K p)
  rw [← h, RingEquiv.symm_apply_apply]
  exact RingHom.congr_fun (actualImageFactorRing_comp K) p

end EPIPaperISexticProj
