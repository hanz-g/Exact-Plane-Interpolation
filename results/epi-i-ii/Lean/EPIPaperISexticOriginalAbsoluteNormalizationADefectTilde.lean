import EPIPaperISexticOriginalAbsoluteNormalizationAPushforwardRestriction
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Global sections of the true defect restricted to the original affine
A, as an affine-module categorical cokernel. This uses the two specific
tilde counit isomorphisms, not preservation of cokernels by arbitrary Γ. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

private theorem originalAffine_fromTilde_of_iso {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (e : M ≅ N) [IsIso N.fromTildeΓ] :
    IsIso M.fromTildeΓ := by
  rcases (isIso_fromTildeΓ_iff (M := N)).mp (inferInstance : IsIso N.fromTildeΓ) with
    ⟨P, ⟨i⟩⟩
  exact (isIso_fromTildeΓ_iff (M := M)).mpr ⟨P, ⟨i ≪≫ e.symm⟩⟩

private def originalAffine_cokernelSectionsIso {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (a : M ⟶ N) [hM : IsIso M.fromTildeΓ] [hN : IsIso N.fromTildeΓ] :
    (moduleSpecΓFunctor (R := R)).obj (cokernel a) ≅
      cokernel ((moduleSpecΓFunctor (R := R)).map a) := by
  let G := moduleSpecΓFunctor (R := R)
  let F := tilde.functor R
  let b := G.map a
  have h :
      F.map b ≫ N.fromTildeΓ = M.fromTildeΓ ≫ a :=
    (Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality a
  let eM : F.obj (G.obj M) ≅ M :=
    @asIso ((Spec R).Modules) _ _ _ M.fromTildeΓ hM
  let eN : F.obj (G.obj N) ≅ N :=
    @asIso ((Spec R).Modules) _ _ _ N.fromTildeΓ hN
  let e : F.obj (cokernel b) ≅ cokernel a :=
    PreservesCokernel.iso F b ≪≫
      cokernel.mapIso (F.map b) a eM eN h
  exact G.mapIso e.symm ≪≫ (tilde.toTildeΓNatIso (R := R)).symm.app (cokernel b)

variable (K : Type u) [Field K] [CharZero K]

abbrev originalNormalizationARestrictedUnit :
    (Spec (CommRingCat.of (AffineImageRing K))).Modules :=
  (Scheme.Modules.restrictFunctor (originalY0SpecInclusion K)).obj
    (SheafOfModules.unit (LiteralSexticQuotientProj K).ringCatSheaf)

abbrev originalNormalizationARestrictedArrow :
    originalNormalizationARestrictedUnit K ⟶ originalNormalizationAPushforwardRestricted K :=
  (Scheme.Modules.restrictFunctor (originalY0SpecInclusion K)).map
    (literalOriginalAbsNormalizationModuleArrow K)

abbrev originalNormalizationARestrictedDefect :
    (Spec (CommRingCat.of (AffineImageRing K))).Modules :=
  (Scheme.Modules.restrictFunctor (originalY0SpecInclusion K)).obj
    (literalOriginalAbsNormalizationDefect K)

omit [CharZero K] in
theorem originalNormalizationA_restrictedUnit_fromTildeIsIso :
    IsIso (originalNormalizationARestrictedUnit K).fromTildeΓ :=
  originalAffine_fromTilde_of_iso (Scheme.Modules.restrictUnitIso (originalY0SpecInclusion K))

theorem originalNormalizationA_restrictedPushforward_fromTildeIsIso :
    IsIso (originalNormalizationAPushforwardRestricted K).fromTildeΓ := by
  let _ : IsIso (originalNormalizationAPushforwardOnSpec K).fromTildeΓ :=
    isIso_fromTildeΓ_pushforward (originalNormalizationASectionMap K)
      (SheafOfModules.unit (Spec _).ringCatSheaf)
  exact originalAffine_fromTilde_of_iso (originalNormalizationAPushforwardRestrictIso K)

set_option backward.isDefEq.respectTransparency false in
/-- Actual affine Γ of the restriction of the original global D, not a
replacement by a cokernel sheaf formed on an unrelated chart. -/
def originalNormalizationA_defectSectionsCokernelIso :
    (moduleSpecΓFunctor (R := CommRingCat.of (AffineImageRing K))).obj
        (originalNormalizationARestrictedDefect K) ≅
      cokernel ((moduleSpecΓFunctor (R := CommRingCat.of (AffineImageRing K))).map
        (originalNormalizationARestrictedArrow K)) := by
  let j := originalY0SpecInclusion K
  let E := Scheme.Modules.restrictFunctor j
  let G := moduleSpecΓFunctor (R := CommRingCat.of (AffineImageRing K))
  let η := literalOriginalAbsNormalizationModuleArrow K
  let _ : IsIso (originalNormalizationARestrictedUnit K).fromTildeΓ :=
    originalNormalizationA_restrictedUnit_fromTildeIsIso K
  let _ : IsIso (originalNormalizationAPushforwardRestricted K).fromTildeΓ :=
    originalNormalizationA_restrictedPushforward_fromTildeIsIso K
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts E
  let _ : E.Additive := Functor.additive_of_preservesBinaryBiproducts E
  let e : originalNormalizationARestrictedDefect K ≅
      cokernel (originalNormalizationARestrictedArrow K) := PreservesCokernel.iso E η
  exact G.mapIso e ≪≫ originalAffine_cokernelSectionsIso
    (R := CommRingCat.of (AffineImageRing K)) (originalNormalizationARestrictedArrow K)
    (hM := originalNormalizationA_restrictedUnit_fromTildeIsIso K)
    (hN := originalNormalizationA_restrictedPushforward_fromTildeIsIso K)

end EPIPaperISexticProj
