import EPIPaperISexticOriginalY0NamedChartRing
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! Coefficients on the actual qY₀ chart. The two maps into the original
ordinary localization agree; this is not a new K-algebra model for the quotient. -/
noncomputable section

open HomogeneousLocalization
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def originalY0GradeZeroCoefficients : K →+* literalSexticQuotientPiece K 0 :=
  ((literalSexticGradedQuotientHom K).gradedZeroRingHom).comp (algebraMap K (planeGrade K 0))

def originalY0NamedCoefficients : K →+* LiteralY0NamedChart K :=
  (fromZeroRingHom (literalSexticQuotientPiece K)
    (Submonoid.powers (literalSexticGradedQuotientHom K (planeY K 0)))).comp
      (originalY0GradeZeroCoefficients K)

private theorem originalY0NamedChart_value_mk (p : AffPlane K) :
    algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K)
      (literalY0AffineImageToNamedChart K (Ideal.Quotient.mk (affineImageIdeal K) p)) =
    literalY0ToQuotientOrd K (planeWrite K p) := by
  have h := (literalY0NamedChartDegreeZeroEquiv K).apply_symm_apply
    (literalY0AffineImageEquiv K (Ideal.Quotient.mk (affineImageIdeal K) p))
  change literalY0NamedChartDegreeZeroEquiv K
    (literalY0AffineImageToNamedChart K (Ideal.Quotient.mk (affineImageIdeal K) p)) =
    literalY0AffineImageEquiv K (Ideal.Quotient.mk (affineImageIdeal K) p) at h
  exact (congrArg (fun z : LiteralY0DegreeZero K => (z : LiteralY0OrdQuot K)) h).trans
    (literalY0AffineImageEquiv_mk K p)

theorem originalY0NamedCoefficients_value (c : K) :
    algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K) (originalY0NamedCoefficients K c) =
      algebraMap (SexticLiteralQuot K) (LiteralY0OrdQuot K)
        (literalSexticProjectiveQuotient K (MvPolynomial.C c)) := by
  let P := Submonoid.powers (literalSexticGradedQuotientHom K (planeY K 0))
  let c₀ := originalY0GradeZeroCoefficients K c
  have hq : (c₀ : SexticLiteralQuot K) =
      literalSexticProjectiveQuotient K (MvPolynomial.C c) := rfl
  change (fromZeroRingHom (literalSexticQuotientPiece K) P c₀).val = _
  exact (val_fromZeroRingHom (literalSexticQuotientPiece K) P c₀).trans
    (congrArg (algebraMap (SexticLiteralQuot K) (LiteralY0OrdQuot K)) hq)

theorem originalY0NamedCoefficients_read (c : K) :
    literalY0AffineImageToNamedChart K (algebraMap K (AffineImageRing K) c) =
      originalY0NamedCoefficients K c := by
  have hc : MvPolynomial.C c ∈ planeGrade K (0 • (1 : ℕ)) := by
    simpa only [zero_nsmul, MvPolynomial.algebraMap_eq] using
      (SetLike.algebraMap_mem_graded (planeGrade K) c)
  let x : Tgt0 K := Away.mk (planeGrade K) (planeY_grade K 0) 0 (MvPolynomial.C c) hc
  have hx : x = algebraMap K (Tgt0 K) c := by
    simpa only [MvPolynomial.algebraMap_eq] using
      (Away.mk_zero_eq_algebraMap (𝒜 := planeGrade K) (planeY_grade K 0) c)
  have hw : planeWrite K (MvPolynomial.C c) = x :=
    (show planeWrite K (MvPolynomial.C c) = algebraMap K (Tgt0 K) c from
      (planeWrite K).commutes c).trans hx.symm
  refine (HomogeneousLocalization.val_injective
    (Submonoid.powers (literalSexticGradedQuotientHom K (planeY K 0)))) ?_
  change algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K)
      (literalY0AffineImageToNamedChart K (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.C c))) =
    algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K) (originalY0NamedCoefficients K c)
  calc
    _ = literalY0ToQuotientOrd K (planeWrite K (MvPolynomial.C c)) :=
      originalY0NamedChart_value_mk K (MvPolynomial.C c)
    _ = literalY0ToQuotientOrd K x := congrArg (literalY0ToQuotientOrd K) hw
    _ = algebraMap (SexticLiteralQuot K) (LiteralY0OrdQuot K)
        (literalSexticProjectiveQuotient K (MvPolynomial.C c)) :=
      (literalY0GradedAway_value K x).symm.trans (literalY0GradedAway_const K c hc)
    _ = _ := (originalY0NamedCoefficients_value K c).symm

theorem originalY0NamedCoefficients_inverse :
    (literalY0AffineImageToNamedChart K).symm.toRingHom.comp (originalY0NamedCoefficients K) =
      algebraMap K (AffineImageRing K) := by
  apply RingHom.ext
  intro c
  apply (literalY0AffineImageToNamedChart K).injective
  change literalY0AffineImageToNamedChart K
    ((literalY0AffineImageToNamedChart K).symm (originalY0NamedCoefficients K c)) =
      literalY0AffineImageToNamedChart K (algebraMap K (AffineImageRing K) c)
  rw [RingEquiv.apply_symm_apply]
  exact (originalY0NamedCoefficients_read K c).symm

end EPIPaperISexticProj
