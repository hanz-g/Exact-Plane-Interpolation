import EPIPaperISexticOriginalCobleDVRSecondActualConormalPairRefinement
import EPIPaperISexticOriginalCobleDVRSecondGammaCommonAffineRefinement

/-! The genuine Gamma affine charts carrying the actual first-family
regular pair form a topological basis, not an abstract covering. This
is the precise input of the native basis short-exact criterion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev T := OriginalCobleDVRSecondCentralPairIndex K v

def originalCobleDVRSecondActualConormalPairChartOpen (r : T K v) : (G K).Opens :=
  (c K v)⁻¹ᵁ r.U.val

theorem original_Coble_DVR_second_actual_conormal_pair_basis :
    Opens.IsBasis (Set.range (originalCobleDVRSecondActualConormalPairChartOpen K v)) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro B x hx
  let x₀ := originalCobleActualStrictTransformInclusion K x
  obtain ⟨U,hU,hD,tτ,tg,hτ,hI,hgτ,hτg⟩ :=
    originalCobleDVRSecondCenter_nativePair_every_old_point K v x₀
  let r : T K v := ⟨U,tτ,tg,hD,hτ,hI,hgτ,hτg⟩
  have hc : c K v x∈U.val := by
    change (originalCobleActualStrictTransformInclusion K≫originalCobleDVROldToFirst K v) x∈U.val
    rw [Scheme.Hom.comp_apply]
    exact hU
  obtain ⟨V,hV,_,hxV,hVB⟩ :=
    originalCobleDVRSecondGamma_common_first_affine_refinement K v U U B x hx hc hc
  let r' := originalCobleDVRSecondActualConormalRestrictedPair K v r V hV (c K v x) hxV
  have hU' : r'.U=V := original_Coble_DVR_second_actual_conormal_restricted_pair_open
    K v r V hV (c K v x) hxV
  let W := originalCobleDVRSecondActualConormalPairChartOpen K v r'
  have hW : W=(c K v)⁻¹ᵁ V.val :=
    congrArg (fun A : (Y K v).affineOpens => (c K v)⁻¹ᵁ A.val) hU'
  exact ⟨W,⟨r',rfl⟩,hW.symm ▸ ((Scheme.Hom.mem_preimage _).mpr hxV),hW.le.trans hVB⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
