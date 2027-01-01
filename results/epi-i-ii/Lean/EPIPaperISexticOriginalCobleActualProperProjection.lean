import EPIPaperISexticOriginalCobleActualStrictTransformToCurve
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Properness of the original glued E0 projection, and of the same
schematic strict transform over the original sextic. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase TwoOpenRees TwoOpenRelativeCover TwoOpenRelativeGlue OverOriginalPlane
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

private theorem originalCobleReesAffineProjection_isProper
    {K : Type u} [Field K] (a b : Fin 10 → K) :
    IsProper (actualX₀Projection a b) := by
  let J : Ideal (Poly₂ K) := coordinateCenter a b
  have : IsNoetherianRing (Poly₂ K) := Algebra.FiniteType.isNoetherianRing K (Poly₂ K)
  have hTower : IsScalarTower (Poly₂ K) (reesAlgebra.grade J 0) (reesAlgebra J) := by
    constructor
    intro x y z
    change (x • (y : reesAlgebra J)) * z = x • ((y : reesAlgebra J) * z)
    simp only [Algebra.smul_def,mul_assoc]
  have hReesFinite : Algebra.FiniteType (Poly₂ K) (reesAlgebra J) := inferInstance
  have : Algebra.FiniteType (reesAlgebra.grade J 0) (reesAlgebra J) :=
    @Algebra.FiniteType.of_restrictScalars_finiteType (Poly₂ K) (reesAlgebra.grade J 0) (reesAlgebra J)
      _ _ _ _ _ _ hTower hReesFinite
  have : IsProper (Proj.toSpecZero (reesAlgebra.grade J)) := inferInstance
  let e : CommRingCat.of (Poly₂ K) ≅ CommRingCat.of (reesAlgebra.grade J 0) :=
    (reesAlgebra.gradeZeroEquiv J).toCommRingCatIso
  change IsProper (Proj.toSpecZero (reesAlgebra.grade J) ≫ Spec.map e.hom)
  infer_instance

private theorem originalCobleProperPullbackSnd
    {A B X P : Scheme.{u}} {m : P ⟶ B} {l : P ⟶ A} {j : B ⟶ X} {f : A ⟶ X}
    (H : IsPullback m l j f) (hm : IsProper m) : IsProper (pullback.snd f j) := by
  let e : P ≅ pullback f j := H.flip.isoPullback
  have he : e.hom ≫ pullback.snd f j = m := H.flip.isoPullback_hom_snd
  have hp : IsProper (e.hom ≫ pullback.snd f j) := he.symm ▸ hm
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProper e.hom (pullback.snd f j)).mp hp

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleGluedOldProjection_isProper :
    IsProper (originalCobleGluedOldProjection K) := by
  let a := originalCobleOldRosterA K
  let b := originalCobleOldRosterB K
  let I := originalCobleOldCenterIdeal K
  let f := originalCobleGluedOldProjection K
  let C : (originalPlane K).OpenCover.{0} := originalSpanOpenCover a b I rfl
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (f := f) C ?_
  change ∀ i : WalkingSpan, IsProper (pullback.snd f (originalBaseArrow I i))
  rintro (_ | _ | _)
  · have hi : IsIso (overlapProjection a b I) := overlapProjection_isIso a b I rfl
    let _ : IsIso (overlapProjection a b I) := hi
    exact originalCobleProperPullbackSnd (originalTwoOpen_overlap_cartesian a b I rfl)
      (inferInstance : IsProper (overlapProjection a b I))
  · exact originalCobleProperPullbackSnd (originalTwoOpen_left_cartesian a b I rfl)
      (originalCobleReesAffineProjection_isProper a b)
  · exact originalCobleProperPullbackSnd (originalTwoOpen_right_cartesian a b I rfl)
      (inferInstance : IsProper (𝟙 (Scheme.Opens.toScheme (X := originalPlane K) (centerComplement I))))

theorem originalCobleActualStrictTransformToCurve_isProper :
    IsProper (originalCobleActualStrictTransformToCurve K) := by
  let f := originalCobleActualStrictTransformToCurve K
  let q := literalSexticOriginalQuotientToPlane K
  let j := originalCobleActualStrictTransformInclusion K
  let π := originalCobleGluedOldProjection K
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  let _ : IsClosedImmersion j := inferInstanceAs
    (IsClosedImmersion (originalCobleStrictTransformIdeal K).subschemeι)
  let _ : IsProper π := originalCobleGluedOldProjection_isProper K
  let _ : IsProper (f ≫ q) :=
    (originalCobleActualStrictTransformToCurve_over_plane K).symm ▸
      (inferInstance : IsProper (j ≫ π))
  exact IsProper.of_comp f q

end EPIPaperISexticProj.E0AlgebraicSpecialization
