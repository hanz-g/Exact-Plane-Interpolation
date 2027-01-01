import EPIPaperISexticOriginalCobleDVRSecondCanonicalOldWholeIso
import EPIPaperISexticOriginalCobleDVRSecondCanonicalOldSeam
import EPIPaperISexticOriginalCobleDVRSecondOriginalSchematicCentralUnion

/-! Original Coble central degeneration: original Old embeds as the
canonical old closure, the schematic union with the actual W is the
whole actual Z, and the intersection is the original Γ. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

local instance : IsIso (originalCobleDVRSecondOldClosureToOriginal K v) :=
  originalCobleDVRSecondOldClosureToOriginal_isIso K v

abbrev originalCobleDVRSecondCentralOldInclusion := originalCobleDVRSecondCanonicalOldSection K v
abbrev originalCobleDVRSecondCentralGammaToW := originalCobleDVRSecondCanonicalOldSeamToW K v

theorem originalCobleDVRSecondCentralOldInclusion_isClosedImmersion :
    IsClosedImmersion (originalCobleDVRSecondCentralOldInclusion K v) :=
  originalCobleDVRSecondCanonicalOldSection_isClosedImmersion K v

theorem originalCobleDVRSecondCentralOldInclusion_over_old :
    originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToOld K v = 𝟙 _ :=
  originalCobleDVRSecondCanonicalOldSection_over_old K v

theorem originalCobleDVRSecondCentralGammaSeam_cartesian :
    IsPullback (originalCobleStrictTransformIdeal K).subschemeι
      (originalCobleDVRSecondCentralGammaToW K v)
      (originalCobleDVRSecondCentralOldInclusion K v) (originalCobleDVRSecondGlobalWToCentral K v) :=
  originalCobleDVRSecondCanonicalOldSeam_cartesian K v

theorem originalCobleDVRSecondCentralOldAndW_schematic_union :
    (originalCobleDVRSecondCentralOldInclusion K v).ker ⊓ (originalCobleDVRSecondGlobalWToCentral K v).ker = ⊥ := by
  have hX : (originalCobleDVRSecondCentralOldInclusion K v).ker =
      (originalCobleDVRSecondOldClosureToCentral K v).ker :=
    Scheme.Hom.ker_comp_of_isIso (inv (originalCobleDVRSecondOldClosureToOriginal K v))
      (originalCobleDVRSecondOldClosureToCentral K v)
  exact (congrArg₂ (· ⊓ ·) hX rfl).trans (originalCobleDVRSecond_central_is_schematic_union K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
