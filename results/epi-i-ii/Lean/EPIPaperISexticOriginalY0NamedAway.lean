import EPIPaperISexticOriginalQuotientGradedInstance
import EPIPaperISexticOriginalY0QuotientDegreeZero
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! The actual homogeneous localization at the literal original qY₀, and its value in the
already-verified ordinary localization at the same element. -/
noncomputable section

namespace EPIPaperISexticProj

open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev qg := literalSexticGradedQuotientHom K
private abbrev qy : SexticLiteralQuot K := qg K (planeY K 0)
private abbrev α : SexticLiteralQuot K →+* LiteralY0OrdQuot K := algebraMap _ _

abbrev LiteralY0NamedChart :=
  Away (literalSexticQuotientPiece K) (qg K (planeY K 0))

def literalY0GradedAway : Tgt0 K →+* LiteralY0NamedChart K :=
  Away.map (qg K) (planeY K 0)

theorem literalY0GradedAway_surjective : Function.Surjective (literalY0GradedAway K) :=
  Away.map_surjective (literalSexticGradedQuotientHom_surjective K) (planeY_grade K 0)

instance literalY0NamedChartOrdinaryAlgebra :
    Algebra (LiteralY0NamedChart K) (LiteralY0OrdQuot K) :=
  inferInstanceAs (Algebra
    (Away (literalSexticQuotientPiece K) (qy K)) (Localization.Away (qy K)))

def literalY0NamedChartValue : LiteralY0NamedChart K →+* LiteralY0OrdQuot K :=
  algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K)

theorem literalY0NamedChartValue_injective :
    Function.Injective (literalY0NamedChartValue K) :=
  HomogeneousLocalization.val_injective (Submonoid.powers (qy K))

private theorem qY0_value_isUnit : IsUnit (α K (qy K)) :=
  literalY0QuotientDenom K

private theorem namedValue_is_lift :
    literalY0NamedChartValue K =
      Away.lift (literalSexticQuotientPiece K) (α K) (qY0_value_isUnit K) := by
  let L := LiteralY0OrdQuot K
  let _ : IsLocalization.Away (qy K) L :=
    inferInstanceAs (IsLocalization.Away (literalSexticY0Bar K) (LiteralY0OrdQuot K))
  let h := qY0_value_isUnit K
  let e : L →+* L := IsLocalization.Away.lift (qy K) h
  have hComp : e.comp (α K) = α K := IsLocalization.Away.lift_comp (qy K) h
  have hId : e = RingHom.id L :=
    IsLocalization.ringHom_ext (Submonoid.powers (qy K))
      (hComp.trans (RingHom.id_comp (α K)).symm)
  have he : e.comp (literalY0NamedChartValue K) = literalY0NamedChartValue K :=
    (congrArg (fun f : L →+* L => f.comp (literalY0NamedChartValue K)) hId).trans
      (RingHom.id_comp (literalY0NamedChartValue K))
  exact he.symm

/-- One equality of actual ring maps, not only an equality on coordinates. -/
theorem literalY0GradedAway_value_comp :
    (literalY0NamedChartValue K).comp (literalY0GradedAway K) = literalY0ToQuotientOrd K := by
  have h₁ : (literalY0NamedChartValue K).comp (literalY0GradedAway K) =
      (Away.lift (literalSexticQuotientPiece K) (α K) (qY0_value_isUnit K)).comp
        (literalY0GradedAway K) :=
    congrArg (fun f : LiteralY0NamedChart K →+* LiteralY0OrdQuot K =>
      f.comp (literalY0GradedAway K)) (namedValue_is_lift K)
  have h₂ : (Away.lift (literalSexticQuotientPiece K) (α K) (qY0_value_isUnit K)).comp
      (literalY0GradedAway K) = literalY0ToQuotientOrd K :=
    Away.lift_comp_map (α K) (qg K) (s := planeY K 0) (qY0_value_isUnit K)
  exact h₁.trans h₂

theorem literalY0GradedAway_value (z : Tgt0 K) :
    algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K) (literalY0GradedAway K z) =
      literalY0ToQuotientOrd K z :=
  RingHom.congr_fun (literalY0GradedAway_value_comp K) z

theorem literalY0GradedAway_const (c : K)
    (hc : MvPolynomial.C c ∈ planeGrade K (0 • (1 : ℕ))) :
    algebraMap (LiteralY0NamedChart K) (LiteralY0OrdQuot K)
      (literalY0GradedAway K (Away.mk (planeGrade K) (planeY_grade K 0) 0 (MvPolynomial.C c) hc)) =
      algebraMap (SexticLiteralQuot K) (LiteralY0OrdQuot K)
        (literalSexticProjectiveQuotient K (MvPolynomial.C c)) := by
  let z : Tgt0 K := Away.mk (planeGrade K) (planeY_grade K 0) 0 (MvPolynomial.C c) hc
  have h : literalY0ToQuotientOrd K z =
      algebraMap (SexticLiteralQuot K) (LiteralY0OrdQuot K)
        (literalSexticProjectiveQuotient K (MvPolynomial.C c)) := by
    change literalY0ToQuotientOrd K
        (Away.mk (planeGrade K) (planeY_grade K 0) 0 (MvPolynomial.C c) hc) =
      literalY0QuotientValue K (MvPolynomial.C c)
    simpa only [pow_zero, mul_one] using literalY0ToQuotientOrd_clear K 0 (MvPolynomial.C c) hc
  exact (literalY0GradedAway_value K z).trans h

end EPIPaperISexticProj
