import EPIPaperISexticOriginalAbsoluteNormalizationUnmarkedStalkDirect
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Topology.Sheaves.Stalks

/-! The canonical absolute normalization is an isomorphism on affine opens
of the true marked puncture. Convert actual defect support to the ring-stalk
map, then test its actual structure sections, without replacing the curve. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleNormalization_puncture_stalkMap_bijective
    (x : LiteralSexticQuotientProj K) (hx : x ∈ ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)) :
    Function.Bijective (literalOriginalAbsNormalizationPushforwardStalkMap K x).hom :=
  originalAbsoluteNormalization_unmarkedStalkMap_bijective K x
    ((originalCobleMarkedPlaneComplement_preimage_mem_iff K x).mp hx)

omit [CharZero K] [IsAlgClosed K] in
private theorem originalCobleNormalizationToQ_finite_direct [CharZero K] :
    IsFinite (literalOriginalAbsoluteNormalizationToQ K) := by
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  let f := literalSexticOriginalToQuotient K
  let _ : IsIso e.hom := e.isIso_hom
  let _ : IsFinite f := literalSexticOriginalToQuotient_isFinite K
  have hf : IsFinite (e.hom ≫ f) := inferInstance
  exact (congrArg (fun q => IsFinite q)
    (literalOriginalAbsoluteNormalizationIsoSource_over K)).mp hf

theorem originalCobleNormalization_puncture_app_isIso
    (U : (LiteralSexticQuotientProj K).Opens) (hU : U ≤ ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)) :
    IsIso ((literalOriginalAbsoluteNormalizationToQ K).app U) := by
  let Q := LiteralSexticQuotientProj K
  let N := literalOriginalAbsoluteNormalization K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let G : TopCat.Sheaf CommRingCat.{u} (Q : TopCat.{u}) :=
    (TopCat.Sheaf.pushforward CommRingCat.{u} n.base).obj N.sheaf
  let η : Q.sheaf ⟶ G := ⟨n.c⟩
  have hf : Function.Bijective (η.hom.app (op U)) :=
    TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective η U (by
      intro x hx
      exact originalCobleNormalization_puncture_stalkMap_bijective K x (hU hx))
  let e := (RingEquiv.ofBijective (n.app U).hom hf).toCommRingCatIso
  have he : e.hom = n.app U := CommRingCat.hom_ext rfl
  exact (congrArg (fun z => IsIso z) he).mp e.isIso_hom

theorem originalCobleNormalization_puncture_restrict_isIso
    (U : (LiteralSexticQuotientProj K).Opens) (hU : U ≤ ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K))
    (hAffine : IsAffineOpen U) :
    IsIso (morphismRestrict (literalOriginalAbsoluteNormalizationToQ K) U) := by
  let n := literalOriginalAbsoluteNormalizationToQ K
  let _ : IsFinite n := originalCobleNormalizationToQ_finite_direct K
  exact (isIso_morphismRestrict_iff_isIso_app n hAffine).mpr
    (originalCobleNormalization_puncture_app_isIso K U hU)

end EPIPaperISexticProj.E0AlgebraicSpecialization
