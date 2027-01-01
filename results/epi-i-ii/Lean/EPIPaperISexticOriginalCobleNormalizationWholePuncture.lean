import EPIPaperISexticOriginalCobleNormalizationOffMarks
import Mathlib.AlgebraicGeometry.Gluing

/-! The whole original puncture of Q, not only an affine open thereof,
and the original two target opens for the normalization comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleNormalization_puncture_isIso :
    IsIso (morphismRestrict (literalOriginalAbsoluteNormalizationToQ K)
      (((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K))) := by
  let n := literalOriginalAbsoluteNormalizationToQ K
  let W := ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)
  let C := W.toScheme.affineCover
  let V : C.I₀ → W.toScheme.Opens := fun i => (C.f i).opensRange
  have hV : (⨆ i, V i) = ⊤ := C.iSup_opensRange
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme.{u}) (f := morphismRestrict n W) V hV).mpr ?_
  intro i
  let U := W.ι ''ᵁ V i
  have hU : U ≤ W :=
    (W.ι.image_mono (show V i ≤ ⊤ from le_top)).trans_eq
      ((Scheme.Hom.image_top_eq_opensRange W.ι).trans W.opensRange_ι)
  have hVa : IsAffineOpen (V i) :=
    isAffineOpen_opensRange (C.f i)
  have hUa : IsAffineOpen U := hVa.image_of_isOpenImmersion W.ι
  exact ((MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
    (morphismRestrictRestrict n W (V i))).mpr
      (originalCobleNormalization_puncture_restrict_isIso K U hU hUa)

def originalCobleNormalizationRightLeg :
    (((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)).toScheme ⟶ literalOriginalAbsoluteNormalization K := by
  let n := literalOriginalAbsoluteNormalizationToQ K
  let V := ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)
  let _ : IsIso (morphismRestrict n V) := originalCobleNormalization_puncture_isIso K
  exact inv (morphismRestrict n V) ≫ (n ⁻¹ᵁ V).ι

theorem originalCobleNormalizationRightLeg_over_curve :
    originalCobleNormalizationRightLeg K ≫ literalOriginalAbsoluteNormalizationToQ K =
      (((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)).ι := by
  let n := literalOriginalAbsoluteNormalizationToQ K
  let V := ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)
  let a := morphismRestrict n V
  let _ : IsIso a := originalCobleNormalization_puncture_isIso K
  change (inv a ≫ (n ⁻¹ᵁ V).ι) ≫ n = V.ι
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun s => inv a ≫ s) (morphismRestrict_ι n V).symm).trans
      ((Category.assoc _ _ _).symm.trans (IsIso.inv_hom_id_assoc a V.ι)))

theorem originalCobleNormalization_two_target_opens_cover :
    literalSexticQuotientY0Open K ⊔ ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K) = ⊤ :=
  originalCobleMarkedPlaneComplement_preimage_sup_Y0 K

end EPIPaperISexticProj.E0AlgebraicSpecialization
