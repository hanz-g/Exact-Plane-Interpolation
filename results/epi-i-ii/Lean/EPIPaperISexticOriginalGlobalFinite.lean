import EPIPaperISexticOriginalPlaneStandardCover
import EPIPaperISexticOriginalPlaneChartFinite
import EPIPaperISexticOriginalQuotientPlaneClosed

/-! Finiteness of the actual global sextic map into the plane, and
then of its actual factor through the original closed quotient Proj.
Neither a degree computation nor a normalization claim is made here. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalSexticOriginalToPlane_isFinite :
    IsFinite (literalSexticOriginalToPlane K) := by
  let P : MorphismProperty Scheme.{u} := @IsFinite
  have hAffine : HasAffineProperty P (fun X _ f _ => IsAffine X ∧ RingHom.Finite (f.appTop).hom) :=
    AlgebraicGeometry.IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
  let _ : IsZariskiLocalAtTarget P :=
    @HasAffineProperty.instIsZariskiLocalAtTarget P _ hAffine
  let f : Proj (grade K) ⟶ Proj (planeGrade K) := literalSexticOriginalToPlane K
  let C : (Proj (planeGrade K)).OpenCover := (literalSexticOriginalPlaneAffineCover K).openCover
  have h : ∀ i, P (C.pullbackHom f i) := by
    intro i
    change IsFinite (pullback.snd f (literalSexticOriginalPlaneInclusion K i))
    exact literalSexticOriginalPlaneChart_baseChange_isFinite K i
  exact (IsZariskiLocalAtTarget.iff_of_openCover (P := P) (f := f) C).mpr h

theorem literalSexticOriginalToQuotient_isFinite :
    IsFinite (literalSexticOriginalToQuotient K) := by
  let f : Proj (grade K) ⟶ LiteralSexticQuotientProj K := literalSexticOriginalToQuotient K
  let j : LiteralSexticQuotientProj K ⟶ Proj (planeGrade K) :=
    literalSexticOriginalQuotientToPlane K
  let _ : IsClosedImmersion j := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  let _ : IsFinite j := inferInstance
  have h : IsFinite (f ≫ j) := literalSexticOriginalToPlane_isFinite K
  exact (IsFinite.comp_iff (f := f) (g := j)).mp h

end EPIPaperISexticProj
