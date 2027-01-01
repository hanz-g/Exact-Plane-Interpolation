import EPIPaperISexticOriginalAbsoluteNormalizationDefectGlobalScalar

/-! Global K-linear dimension of the actual original normalization defect
with the field action induced by the original structural morphism Q→Spec K.
There is no arithmetic genus or higher cohomology conclusion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions OriginalNormalizationDefectGlobalActions
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem originalNormalizationDefect_originalResidue_coeff (i : ActualE0PairIndex) (a : K) :
    originalAMarkedResidue K i (algebraMap K (AffineImageRing K) a) = a :=
  actualAffineImageParamRead_scalar K _ _ a

set_option backward.isDefEq.respectTransparency false in
/-- The global coefficients are the same ten original paired differences,
by the actual global restriction and its original K-linear readback. -/
def originalNormalizationDefectGlobalToOriginalPairs :
    OriginalNormalizationDefectGlobalSections K ≃ₗ[K] (ActualE0PairIndex → K) := by
  let G := moduleSpecΓFunctor (R := CommRingCat.of (AffineImageRing K))
  let M := originalNormalizationARestrictedDefect K
  let e : G.obj M ≃ₗ[AffineImageRing K] (ActualE0PairIndex → K) :=
    (originalNormalizationADefectSectionsIsoRangeQuotient K).toLinearEquiv.trans
      (originalANormalizationCokernelEquivR K)
  let α : OriginalNormalizationDefectGlobalSections K ≃+ G.obj M :=
    AddEquiv.ofBijective (originalNormalizationDefect_globalToAffineTopHom K).hom
      (originalNormalizationDefect_globalToAffineTop_bijective K)
  refine { __ := α.trans e.toAddEquiv, map_smul' := ?_ }
  intro a s
  change e (α (a • s)) = a • e (α s)
  have hα : α (a • s) = (algebraMap K (AffineImageRing K) a) • α s :=
    originalNormalizationDefect_globalToAffineTop_smul K a s
  have he : e (α (a • s)) = (algebraMap K (AffineImageRing K) a) • e (α s) :=
    (congrArg e hα).trans (e.map_smul _ _)
  apply he.trans
  funext i
  change originalAMarkedResidue K i (algebraMap K (AffineImageRing K) a) * e (α s) i =
    a * e (α s) i
  exact congrArg (fun c : K => c * e (α s) i)
    (originalNormalizationDefect_originalResidue_coeff K i a)

theorem originalNormalizationDefectGlobalSections_finrank :
    Module.finrank K (OriginalNormalizationDefectGlobalSections K) = 10 := by
  let b : Module.Basis ActualE0PairIndex K (OriginalNormalizationDefectGlobalSections K) :=
    (Pi.basisFun K ActualE0PairIndex).map (originalNormalizationDefectGlobalToOriginalPairs K).symm
  have hc : Fintype.card ActualE0PairIndex = 10 := by
    change Fintype.card (Fin 2 × Fin 5) = 10
    simp [Fintype.card_prod]
  exact (Module.finrank_eq_card_basis b).trans hc

end EPIPaperISexticProj
