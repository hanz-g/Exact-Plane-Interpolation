import EPIPaperISexticOriginalY0NamedAway

/-! The qY₀ chart and the original affine image coefficient and coordinate readback, using only
the existing ordinary degree-zero comparison and the same graded-away map. -/
noncomputable section

namespace EPIPaperISexticProj

open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private theorem named_range (y : LiteralY0NamedChart K) :
    literalY0NamedChartValue K y ∈ LiteralY0DegreeZero K := by
  obtain ⟨x, rfl⟩ := literalY0GradedAway_surjective K y
  exact ⟨x, (literalY0GradedAway_value K x).symm⟩

private def toDegreeZero : LiteralY0NamedChart K →+* LiteralY0DegreeZero K :=
  RingHom.codRestrict (literalY0NamedChartValue K) (LiteralY0DegreeZero K) (named_range K)

private theorem toDegreeZero_bijective : Function.Bijective (toDegreeZero K) := by
  constructor
  · intro x y h
    exact literalY0NamedChartValue_injective K
      (congrArg (fun w : LiteralY0DegreeZero K => (w : LiteralY0OrdQuot K)) h)
  · intro w
    obtain ⟨x, hx⟩ := w.property
    exact ⟨literalY0GradedAway K x,
      Subtype.ext ((literalY0GradedAway_value K x).trans hx)⟩

def literalY0NamedChartDegreeZeroEquiv :
    LiteralY0NamedChart K ≃+* LiteralY0DegreeZero K :=
  RingEquiv.ofBijective (toDegreeZero K) (toDegreeZero_bijective K)

theorem literalY0NamedChartDegreeZeroEquiv_value (y : LiteralY0NamedChart K) :
    (↑(literalY0NamedChartDegreeZeroEquiv K y) : LiteralY0OrdQuot K) =
      algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K) y := rfl

theorem literalY0NamedChartDegreeZeroEquiv_away (z : Tgt0 K) :
    literalY0NamedChartDegreeZeroEquiv K (literalY0GradedAway K z) =
      (literalY0ToQuotientOrd K).rangeRestrict z :=
  Subtype.ext (literalY0GradedAway_value K z)

def literalY0AffineImageToNamedChart : AffineImageRing K ≃+* LiteralY0NamedChart K :=
  (literalY0AffineImageEquiv K).trans (literalY0NamedChartDegreeZeroEquiv K).symm

private theorem affineImageToNamedChart_read_degreeZero (x : AffineImageRing K) :
    literalY0NamedChartDegreeZeroEquiv K (literalY0AffineImageToNamedChart K x) =
      literalY0AffineImageEquiv K x :=
  (literalY0NamedChartDegreeZeroEquiv K).apply_symm_apply (literalY0AffineImageEquiv K x)

theorem literalY0AffineImageToNamedChart_mk (p : AffPlane K) :
    algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K)
      (literalY0AffineImageToNamedChart K (Ideal.Quotient.mk (affineImageIdeal K) p)) =
        literalY0ToQuotientOrd K (planeWrite K p) := by
  let x := Ideal.Quotient.mk (affineImageIdeal K) p
  exact (literalY0NamedChartDegreeZeroEquiv_value K (literalY0AffineImageToNamedChart K x)).symm.trans
    ((congrArg (fun w : LiteralY0DegreeZero K => (w : LiteralY0OrdQuot K))
      (affineImageToNamedChart_read_degreeZero K x)).trans (literalY0AffineImageEquiv_mk K p))

theorem literalY0AffineImageToNamedChart_mk_natural (p : AffPlane K) :
    literalY0AffineImageToNamedChart K (Ideal.Quotient.mk (affineImageIdeal K) p) =
      literalY0GradedAway K (planeWrite K p) :=
  literalY0NamedChartValue_injective K
    ((literalY0AffineImageToNamedChart_mk K p).trans
      (literalY0GradedAway_value K (planeWrite K p)).symm)

theorem literalY0AffineImageToNamedChart_coordinate (j : Fin 2) :
    algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K)
      (literalY0AffineImageToNamedChart K
        (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j))) =
        literalY0ToQuotientOrd K (planeRatio K j.succ) := by
  let x := Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j)
  exact (literalY0NamedChartDegreeZeroEquiv_value K (literalY0AffineImageToNamedChart K x)).symm.trans
    ((congrArg (fun w : LiteralY0DegreeZero K => (w : LiteralY0OrdQuot K))
      (affineImageToNamedChart_read_degreeZero K x)).trans
        (literalY0AffineImageEquiv_coordinate K j))

theorem literalY0AffineImageToNamedChart_const_value (c : K) :
    algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K)
      (literalY0AffineImageToNamedChart K (algebraMap K (AffineImageRing K) c)) =
        algebraMap (SexticLiteralQuot K) (LiteralY0OrdQuot K)
          (literalSexticProjectiveQuotient K (MvPolynomial.C c)) := by
  have hc : MvPolynomial.C c ∈ planeGrade K (0 • (1 : ℕ)) := by
    simpa only [zero_nsmul, MvPolynomial.algebraMap_eq] using
      (SetLike.algebraMap_mem_graded (planeGrade K) c)
  let z : Tgt0 K := Away.mk (planeGrade K) (planeY_grade K 0) 0 (MvPolynomial.C c) hc
  have hz : z = algebraMap K (Tgt0 K) c := by
    simpa only [MvPolynomial.algebraMap_eq] using
      (Away.mk_zero_eq_algebraMap (𝒜 := planeGrade K) (planeY_grade K 0) c)
  have hw : planeWrite K (MvPolynomial.C c) = z :=
    (show planeWrite K (MvPolynomial.C c) = algebraMap K (Tgt0 K) c from
      (planeWrite K).commutes c).trans hz.symm
  have hmk : algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K)
      (literalY0AffineImageToNamedChart K (algebraMap K (AffineImageRing K) c)) =
        literalY0ToQuotientOrd K (planeWrite K (MvPolynomial.C c)) :=
    literalY0AffineImageToNamedChart_mk K (MvPolynomial.C c)
  exact hmk.trans ((congrArg (literalY0ToQuotientOrd K) hw).trans
    ((literalY0GradedAway_value K z).symm.trans (literalY0GradedAway_const K c hc)))

theorem literalY0AffineImageToNamedChart_factor :
    ((actualImageFactorRing K).comp (literalY0AffineImageToNamedChart K).symm.toRingHom).comp
      (literalY0GradedAway K) = chartPullback K := by
  apply RingHom.ext
  intro z
  have hInv : (literalY0AffineImageToNamedChart K).symm (literalY0GradedAway K z) =
      (literalY0AffineImageEquiv K).symm ((literalY0ToQuotientOrd K).rangeRestrict z) := by
    change (literalY0AffineImageEquiv K).symm
      (literalY0NamedChartDegreeZeroEquiv K (literalY0GradedAway K z)) = _
    exact congrArg (literalY0AffineImageEquiv K).symm (literalY0NamedChartDegreeZeroEquiv_away K z)
  exact (congrArg (actualImageFactorRing K) hInv).trans
    (RingHom.congr_fun (literalY0AffineImageEquiv_factor K) z)

end EPIPaperISexticProj
