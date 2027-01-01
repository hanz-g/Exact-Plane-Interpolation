import EPIPaperISexticOriginalAffineEquationVanishing
import EPIPaperISexticActualAffineImageLocalJet

/-! The literal ambient plane localization at the original affine image marked augmentation, and
its canonical arrow to the actual curve localization. Extracted from the original third-order
candidate before using any Taylor or Hessian input, leaving exactly the same definitions and
statements. -/
noncomputable section
namespace EPIPaperISexticProj

universe u
variable (K : Type u) [Field K] (a : K) (ha : IsUnit a)

def literalOriginalY0PlaneResidue : AffPlane K →+* K :=
  (actualAffineImageParamRead K a ha).comp (Ideal.Quotient.mk (affineImageIdeal K))

def literalOriginalY0PlanePointIdeal : Ideal (AffPlane K) :=
  (literalOriginalY0PlaneResidue K a ha).ker

instance literalOriginalY0PlanePointIdeal_prime :
    (literalOriginalY0PlanePointIdeal K a ha).IsPrime :=
  RingHom.ker_isPrime (literalOriginalY0PlaneResidue K a ha)

abbrev LiteralOriginalY0PlaneLocal :=
  Localization.AtPrime (literalOriginalY0PlanePointIdeal K a ha)

theorem literalOriginalY0PlanePointIdeal_comap :
    Ideal.comap (Ideal.Quotient.mk (affineImageIdeal K)) (actualAffineE0PointIdeal K a ha) =
      literalOriginalY0PlanePointIdeal K a ha := by
  apply Ideal.ext
  intro f
  change actualAffineImageParamRead K a ha (Ideal.Quotient.mk (affineImageIdeal K) f) = 0 ↔
    actualAffineImageParamRead K a ha (Ideal.Quotient.mk (affineImageIdeal K) f) = 0
  exact Iff.rfl

private theorem planeResidue_denom
    (s : (literalOriginalY0PlanePointIdeal K a ha).primeCompl) :
    literalOriginalY0PlaneResidue K a ha s ≠ 0 :=
  fun hz => s.property (RingHom.mem_ker.mpr hz)

def literalOriginalY0PlaneLocalRead : LiteralOriginalY0PlaneLocal K a ha →+* K :=
  IsLocalization.lift (M := (literalOriginalY0PlanePointIdeal K a ha).primeCompl)
    (S := LiteralOriginalY0PlaneLocal K a ha)
    (g := literalOriginalY0PlaneResidue K a ha)
    (fun s => isUnit_iff_ne_zero.mpr (planeResidue_denom K a ha s))

theorem literalOriginalY0PlaneLocalRead_base :
    (literalOriginalY0PlaneLocalRead K a ha).comp
      (algebraMap (AffPlane K) (LiteralOriginalY0PlaneLocal K a ha)) =
        literalOriginalY0PlaneResidue K a ha :=
  IsLocalization.lift_comp _

theorem literalOriginalY0PlaneLocalRead_ker :
    (literalOriginalY0PlaneLocalRead K a ha).ker =
      IsLocalRing.maximalIdeal (LiteralOriginalY0PlaneLocal K a ha) := by
  apply (Localization.AtPrime.eq_maximalIdeal_iff_under_eq
    (I := literalOriginalY0PlanePointIdeal K a ha)).mp
  change Ideal.comap (algebraMap (AffPlane K) (LiteralOriginalY0PlaneLocal K a ha))
      (RingHom.ker (literalOriginalY0PlaneLocalRead K a ha)) =
    RingHom.ker (literalOriginalY0PlaneResidue K a ha)
  apply Ideal.ext
  intro p
  change literalOriginalY0PlaneLocalRead K a ha
      (algebraMap (AffPlane K) (LiteralOriginalY0PlaneLocal K a ha) p) = 0 ↔
    literalOriginalY0PlaneResidue K a ha p = 0
  have h := RingHom.congr_fun (literalOriginalY0PlaneLocalRead_base K a ha) p
  simp only [RingHom.comp_apply] at h
  rw [h]

def literalOriginalY0CurveLocalArrow : AffPlane K →+* ActualE0LocalRing K a ha :=
  (algebraMap (AffineImageRing K) (ActualE0LocalRing K a ha)).comp
    (Ideal.Quotient.mk (affineImageIdeal K))

private theorem planeToCurve_denom
    (s : (literalOriginalY0PlanePointIdeal K a ha).primeCompl) :
    IsUnit (literalOriginalY0CurveLocalArrow K a ha s) := by
  have hs : Ideal.Quotient.mk (affineImageIdeal K) s ∉ actualAffineE0PointIdeal K a ha := by
    intro hz
    have hzero : actualAffineImageParamRead K a ha
        (Ideal.Quotient.mk (affineImageIdeal K) s) = 0 := RingHom.mem_ker.mp hz
    exact planeResidue_denom K a ha s hzero
  change IsUnit (algebraMap (AffineImageRing K) (ActualE0LocalRing K a ha)
    (Ideal.Quotient.mk (affineImageIdeal K) (s : AffPlane K)))
  exact IsLocalization.map_units (ActualE0LocalRing K a ha)
    (⟨Ideal.Quotient.mk (affineImageIdeal K) s, hs⟩ :
      (actualAffineE0PointIdeal K a ha).primeCompl)

def literalOriginalY0PlaneToCurveLocal :
    LiteralOriginalY0PlaneLocal K a ha →+* ActualE0LocalRing K a ha :=
  IsLocalization.lift (M := (literalOriginalY0PlanePointIdeal K a ha).primeCompl)
    (S := LiteralOriginalY0PlaneLocal K a ha) (g := literalOriginalY0CurveLocalArrow K a ha)
    (planeToCurve_denom K a ha)

theorem literalOriginalY0PlaneToCurveLocal_base :
    (literalOriginalY0PlaneToCurveLocal K a ha).comp
      (algebraMap (AffPlane K) (LiteralOriginalY0PlaneLocal K a ha)) =
        literalOriginalY0CurveLocalArrow K a ha :=
  IsLocalization.lift_comp _

theorem literalOriginalY0PlaneToCurveLocal_equation :
    literalOriginalY0PlaneToCurveLocal K a ha
      (algebraMap (AffPlane K) (LiteralOriginalY0PlaneLocal K a ha)
        (literalOriginalY0Equation K)) = 0 := by
  have h := RingHom.congr_fun (literalOriginalY0PlaneToCurveLocal_base K a ha)
    (literalOriginalY0Equation K)
  simp only [RingHom.comp_apply] at h
  rw [h]
  change algebraMap (AffineImageRing K) (ActualE0LocalRing K a ha)
    (Ideal.Quotient.mk (affineImageIdeal K) (literalOriginalY0Equation K)) = 0
  rw [literalOriginalY0Equation_class_zero, map_zero]

end EPIPaperISexticProj
