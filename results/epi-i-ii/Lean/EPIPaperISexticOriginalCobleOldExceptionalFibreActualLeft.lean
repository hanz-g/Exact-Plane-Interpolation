import EPIPaperISexticOriginalCobleStrictTransformExceptionalFibreIntersection

/-! The whole actual original old exceptional fibre over each named
mark lies on the same left arm, schematically and over the original
Spec K. This is the actual E_i of the Γ∩E_i theorem. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0 TwoOpenRees TwoOpenRelativeGlue
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleOldMarkedAffineFieldPoint (i : Fin 10) :=
  affineSpecAt (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)

private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
private abbrev j := originalCobleOldLeftEmbedding K
private abbrev π := originalCobleGluedOldProjection K
private abbrev aff (i : Fin 10) := originalCobleOldMarkedAffineFieldPoint K i
private abbrev mark (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)

theorem originalCobleOldMarkedAffineFieldPoint_over_plane (i : Fin 10) :
    aff K i ≫ parameterization K = mark K i := by
  change originalPointX₀ (originalCobleOldRosterA K i) (originalCobleOldRosterB K i) =
    originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫ literalSexticOriginalQuotientToPlane K
  exact (originalCobleMarkedFieldPoint_old_plane K (originalCobleFinTenOrder i)).symm

abbrev OriginalCobleOldExceptionalLeftFibre (i : Fin 10) := pullback (πL K) (aff K i)

theorem originalCobleOldExceptionalLeftFibre_cartesian (i : Fin 10) :
    IsPullback (pullback.fst (πL K) (aff K i) ≫ j K) (pullback.snd (πL K) (aff K i))
      (π K) (mark K i) := by
  have HL : IsPullback (πL K) (j K) (parameterization K) (π K) :=
    originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl
  have H := (IsPullback.of_hasPullback (πL K) (aff K i)).paste_horiz HL.flip
  rw [originalCobleOldMarkedAffineFieldPoint_over_plane K i] at H
  exact H

def originalCobleOldExceptionalLeftFibreIso (i : Fin 10) :
    OriginalCobleOldExceptionalLeftFibre K i ≅
      OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i) :=
  (originalCobleOldExceptionalLeftFibre_cartesian K i).isoPullback

theorem originalCobleOldExceptionalLeftFibreIso_over_both (i : Fin 10) :
    (originalCobleOldExceptionalLeftFibreIso K i).hom ≫ pullback.fst (π K) (mark K i) =
      pullback.fst (πL K) (aff K i) ≫ j K ∧
    (originalCobleOldExceptionalLeftFibreIso K i).hom ≫ pullback.snd (π K) (mark K i) =
      pullback.snd (πL K) (aff K i) :=
  ⟨(originalCobleOldExceptionalLeftFibre_cartesian K i).isoPullback_hom_fst,
    (originalCobleOldExceptionalLeftFibre_cartesian K i).isoPullback_hom_snd⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
