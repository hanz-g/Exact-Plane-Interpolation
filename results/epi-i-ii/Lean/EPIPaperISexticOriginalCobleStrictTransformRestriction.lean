import EPIPaperISexticOriginalCobleStrictTransformCore
import EPIPaperISexticOriginalCoblePuncturedSexticNoetherian
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.NoetherianSpace

/-! Restrict the actual original schematic closure back along the same
open immersion. The reappearing ideal is the actual pulled original plane
sextic's ideal, not an equal-support replacement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem old_sextic_restrict_cartesian :
    IsPullback (originalCoblePuncturedSexticInclusion K) (𝟙 (OriginalCoblePuncturedSextic K))
      (originalCobleOldPuncturedLeg K) (originalCoblePuncturedSexticToOld K) := by
  let j := originalCobleOldPuncturedLeg K
  let s := originalCoblePuncturedSexticInclusion K
  let _ : IsOpenImmersion j := (inferInstance : IsOpenImmersion (originalCobleOldPuncturedOpen K).ι)
  let _ : Mono j := inferInstance
  exact IsPullback.of_vert_isIso_mono
    (show CommSq s (𝟙 (OriginalCoblePuncturedSextic K)) j (s ≫ j) from
      ⟨(Category.id_comp (s ≫ j)).symm⟩)

theorem originalCoblePuncturedSexticToOld_quasiCompact :
    QuasiCompact (originalCoblePuncturedSexticToOld K) := by
  let _ : TopologicalSpace.NoetherianSpace (OriginalCoblePuncturedSextic K) :=
    originalCobleOldPuncturedSextic_noetherianSpace K
  exact quasiCompact_of_noetherianSpace_source (originalCoblePuncturedSexticToOld K)

theorem originalCobleStrictTransformIdeal_restrict_eq_pulled :
    (originalCobleStrictTransformIdeal K).comap (originalCobleOldPuncturedLeg K) =
      ((literalSexticOriginalQuotientToPlane K).ker.comap
        (originalCobleGluedOldProjection K)).comap (originalCobleOldPuncturedLeg K) := by
  let f := originalCoblePuncturedSexticToOld K
  let s := originalCoblePuncturedSexticInclusion K
  let j := originalCobleOldPuncturedLeg K
  let _ : IsOpenImmersion j := (inferInstance : IsOpenImmersion (originalCobleOldPuncturedOpen K).ι)
  let _ : QuasiCompact f := originalCoblePuncturedSexticToOld_quasiCompact K
  have h : f.ker.comap j = s.ker := by
    apply Scheme.IdealSheafData.ext
    funext V
    exact (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion f.ker j V).trans
      (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f s (𝟙 _) j
        (old_sextic_restrict_cartesian K) V).symm
  exact h.trans (originalCoblePuncturedSexticInclusion_ker K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
