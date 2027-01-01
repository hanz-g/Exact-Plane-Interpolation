import EPIPaperISexticOriginalCobleDVRFirstGammaAxesPhysicalAffines
import EPIPaperISexticOriginalCobleDVRSecondCenterAffineChart

/-! The literal original affine centre arrow lands in the desired
binary axis piece exactly when the genuine closed inverse-image of the
first affine does. This transports no flags, rings or point labels. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev i := originalCobleDVRSecondCenterInclusion K v
private abbrev h := (originalCobleStrictTransformIsoSource K).hom
private abbrev S := Proj (grade K)

theorem originalCobleDVRSecondAxisNativeToBinary_range_iff
    (U : (Y K v).affineOpens) (V : (S K).Opens) :
    let j := originalCobleDVRSecondCenterAffineChart K v U
    (⊤ : (Spec (CommRingCat.of (D K v U))).Opens) ≤ (j ≫ h K) ⁻¹ᵁ V ↔
      (i K v) ⁻¹ᵁ U.val ≤ (h K) ⁻¹ᵁ V := by
  let j := originalCobleDVRSecondCenterAffineChart K v U
  let X := Spec (CommRingCat.of (D K v U))
  have hR : Set.range j = ((i K v) ⁻¹ᵁ U.val : Set (G K)) :=
    originalCobleDVRSecondCenterAffineChart_range K v U
  change (⊤ : X.Opens) ≤ (j ≫ h K) ⁻¹ᵁ V ↔ (i K v) ⁻¹ᵁ U.val ≤ (h K) ⁻¹ᵁ V
  rw [Scheme.Hom.comp_preimage]
  constructor
  · intro hU x hx
    have hx' : x∈Set.range j := (congrArg (fun W : Set (G K) => x∈W) hR).mpr hx
    obtain ⟨z,rfl⟩ := hx'
    exact (Scheme.Hom.mem_preimage j).mp (hU (show z∈(⊤ : X.Opens) from trivial))
  · intro hU z _
    apply (Scheme.Hom.mem_preimage j).mpr
    exact hU ((congrArg (fun W : Set (G K) => j z∈W) hR).mp ⟨z,rfl⟩)

end EPIPaperISexticProj.E0AlgebraicSpecialization
