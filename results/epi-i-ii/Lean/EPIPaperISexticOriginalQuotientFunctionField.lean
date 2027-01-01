import EPIPaperISexticOriginalQuotientIntegral
import Mathlib.AlgebraicGeometry.FunctionField

/-! Rational function field of the original Proj, through the actual
Y₀ open immersion and the original affine substitution. -/
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem originalY0GenericPoint_image :
    originalY0SpecInclusion K (genericPoint (Spec (CommRingCat.of (AffineImageRing K)))) =
      genericPoint (LiteralSexticQuotientProj K) :=
  genericPoint_eq_of_isOpenImmersion (originalY0SpecInclusion K)

def originalY0GenericPullbackIso :
    (LiteralSexticQuotientProj K).functionField ≅
      (Spec (CommRingCat.of (AffineImageRing K))).functionField := by
  let j := originalY0SpecInclusion K
  let η : Spec (CommRingCat.of (AffineImageRing K)) := genericPoint _
  have h : (LiteralSexticQuotientProj K).functionField =
      (LiteralSexticQuotientProj K).presheaf.stalk (j η) :=
    congrArg (fun x : LiteralSexticQuotientProj K =>
      (LiteralSexticQuotientProj K).presheaf.stalk x) (originalY0GenericPoint_image K).symm
  exact eqToIso h ≪≫ asIso (j.stalkMap η)

abbrev OriginalY0AffineFunctionField :=
  (Spec (CommRingCat.of (AffineImageRing K))).functionField

/-- Expose the canonical affine function-field action at the unbundled
coefficient type. The ring map is Mathlib's actual affine generic germ. -/
instance originalY0AffineFunctionField_algebra :
    Algebra (AffineImageRing K) (OriginalY0AffineFunctionField K) := by
  let R : CommRingCat.{u} := CommRingCat.of (AffineImageRing K)
  let : IsDomain R := inferInstanceAs (IsDomain (AffineImageRing K))
  exact AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec R

/-- Transport the official localization instance through the same
bundled/unbundled coefficient ring, with its canonical action. -/
instance originalY0AffineFunctionField_isFractionRing :
    IsFractionRing (AffineImageRing K) (OriginalY0AffineFunctionField K) := by
  let R : CommRingCat.{u} := CommRingCat.of (AffineImageRing K)
  let : IsDomain R := inferInstanceAs (IsDomain (AffineImageRing K))
  delta originalY0AffineFunctionField_algebra
  exact AlgebraicGeometry.functionField_isFractionRing_of_affine R

private def affineGenericFractionEquiv :
    AffineImageField K ≃ₐ[AffineImageRing K] OriginalY0AffineFunctionField K :=
  FractionRing.algEquiv (AffineImageRing K) (OriginalY0AffineFunctionField K)

def originalY0AffineGerm (a : AffineImageRing K) : (LiteralSexticQuotientProj K).functionField :=
  (originalY0GenericPullbackIso K).commRingCatIsoToRingEquiv.symm
    (algebraMap (AffineImageRing K) (OriginalY0AffineFunctionField K) a)

theorem originalY0GenericPullback_affineGerm (a : AffineImageRing K) :
    (originalY0GenericPullbackIso K).hom (originalY0AffineGerm K a) =
      algebraMap (AffineImageRing K) (OriginalY0AffineFunctionField K) a :=
  (originalY0GenericPullbackIso K).commRingCatIsoToRingEquiv.apply_symm_apply _

variable [CharZero K]

def originalSexticQuotientFunctionFieldEquiv :
    (LiteralSexticQuotientProj K).functionField ≃+* RatFunc K :=
  (originalY0GenericPullbackIso K).commRingCatIsoToRingEquiv.trans
    ((affineGenericFractionEquiv K).symm.toRingEquiv.trans
      (affineImageFractionEquiv K).toRingEquiv)

theorem originalSexticQuotientFunctionFieldEquiv_affineGerm (a : AffineImageRing K) :
    originalSexticQuotientFunctionFieldEquiv K (originalY0AffineGerm K a) =
      affineImageInclusion K a := by
  let c := affineGenericFractionEquiv K
  let e := (originalY0GenericPullbackIso K).commRingCatIsoToRingEquiv
  let z := algebraMap (AffineImageRing K) (OriginalY0AffineFunctionField K) a
  have h : c.symm z = algebraMap (AffineImageRing K) (AffineImageField K) a :=
    c.injective ((c.apply_symm_apply z).trans (c.commutes a).symm)
  change affineImageFractionEquiv K (c.symm (e (e.symm z))) = _
  calc
    _ = affineImageFractionEquiv K (c.symm z) :=
      congrArg (fun b => affineImageFractionEquiv K (c.symm b)) (e.apply_symm_apply z)
    _ = affineImageFractionEquiv K (algebraMap (AffineImageRing K) (AffineImageField K) a) :=
      congrArg (fun b => affineImageFractionEquiv K b) h
    _ = _ := affineImageFieldHom_algebraMap K a

theorem originalSexticQuotientFunctionFieldEquiv_coordinate (j : Fin 2) :
    originalSexticQuotientFunctionFieldEquiv K
      (originalY0AffineGerm K (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j))) =
      if j = 0 then EPIPaperISexticRational.f K else EPIPaperISexticRational.g K :=
  (originalSexticQuotientFunctionFieldEquiv_affineGerm K _).trans
    ((affineImageFieldHom_algebraMap K _).symm.trans (affineImageFieldHom_mkX K j))

end EPIPaperISexticProj.E0AlgebraicSpecialization
