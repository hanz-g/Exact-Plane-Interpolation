import EPIPaperISexticOriginalCobleDVRSecondGlobalLocallyNoetherian
import EPIPaperICriticalOriginalProjectivePlaneProper
import BiranIISecondRelativeReesProperCore

/-! Topological quasi-compactness of the same original first and
second DVR families. The finite cover of the second family is obtained
from actual compact Rees charts above a finite affine cover of the
first family, not by assuming compactness of the second family. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.SecondRelativeReesProperCore
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem compact_rees_of_fg {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) :
    CompactSpace (Proj (reesAlgebra.grade I)) := by
  let q := Proj.toSpecCoeff (R := R) (reesAlgebra.grade I)
  let hq : IsProper q := second_rees_toSpecCoeff_isProper_of_fg I hI
  exact @QuasiCompact.compactSpace_of_compactSpace _ _ q
    (@instQuasiCompactOfUniversallyClosed _ _ q hq.toUniversallyClosed) inferInstance

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev p := originalCobleDVRSecondGlobalProjection K v

theorem originalCobleDVRFirstGlued_compactSpace : CompactSpace (F K v) := by
  let P := originalCobleDVRPlane K
  let O : P.Opens := (originalCobleDVRProjectiveCenter K v).support.compl
  let q : P ⟶ Spec (CommRingCat.of (PowerSeries K)) :=
    Proj.toSpecCoeff (originalCobleDVRPlaneGrading K)
  let hq : IsProper q := original_projective_plane_to_coefficient_isProper (PowerSeries K)
  let hN : IsLocallyNoetherian P :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ q hq.toLocallyOfFiniteType inferInstance
  let hC : CompactSpace P := @QuasiCompact.compactSpace_of_compactSpace _ _ q
    (@instQuasiCompactOfUniversallyClosed _ _ q hq.toUniversallyClosed) inferInstance
  let _ : IsNoetherian P := { toIsLocallyNoetherian := hN, toCompactSpace := hC }
  let C := originalCobleDVRFirstTwoArmCover K v
  let _ : Finite C.I₀ := inferInstanceAs (Finite Bool)
  let _ : ∀ i : C.I₀, CompactSpace (C.X i) := by
    intro i
    change Bool at i
    cases i
    · let I := center (originalCobleDVRMarkedArc K v)
      exact compact_rees_of_fg I (IsNoetherian.noetherian I)
    · exact isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (O : Set P))
  exact C.compactSpace

private theorem originalCobleDVRSecond_preimage_affine_compact
    (U : (F K v).affineOpens) : IsCompact ((p K v ⁻¹ᵁ U.val : (X K v).Opens) : Set (X K v)) := by
  let _ : IsLocallyNoetherian (F K v) := originalCobleDVRFirstGlued_isLocallyNoetherian K v
  let I : Ideal Γ(F K v,U.val) := (originalCobleDVRSecondCenter K v).ideal U
  let _ : IsNoetherianRing Γ(F K v,U.val) := IsLocallyNoetherian.component_noetherian U
  let _ : CompactSpace (OriginalCobleDVRSecondNativeAffineRees K v U) :=
    compact_rees_of_fg I (IsNoetherian.noetherian I)
  let H := originalCobleDVRSecondGlobalReesChart_cartesian K v U
  let e : OriginalCobleDVRSecondNativeAffineRees K v U ≅ (p K v ⁻¹ᵁ U.val).toScheme :=
    H.isoIsPullback _ _ (isPullback_morphismRestrict (p K v) U.val)
  exact isCompact_iff_compactSpace.mpr e.hom.homeomorph.compactSpace

theorem originalCobleDVRSecondGlobalRees_compactSpace : CompactSpace (X K v) := by
  let _ : CompactSpace (F K v) := originalCobleDVRFirstGlued_compactSpace K v
  have hU : IsCompact ((⊤ : (F K v).Opens) : Set (F K v)) := isCompact_univ
  obtain ⟨S,hS,hCov⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  let _ : Finite S := hS.to_subtype
  have hEq : (Set.univ : Set (X K v)) =
      ⋃ U : S, ((p K v ⁻¹ᵁ U.val.val : (X K v).Opens) : Set (X K v)) := by
    refine Set.Subset.antisymm ?_ (Set.subset_univ _)
    intro x _
    have hp : (p K v) x ∈ ⨆ U ∈ S, (U : (F K v).Opens) :=
      hCov ▸ Opens.mem_top ((p K v) x)
    obtain ⟨U,hU⟩ := Opens.mem_iSup.mp hp
    obtain ⟨hUS,hxU⟩ := Opens.mem_iSup.mp hU
    exact Set.mem_iUnion.mpr ⟨⟨U,hUS⟩,(Scheme.Hom.mem_preimage (p K v)).mpr hxU⟩
  exact ⟨hEq.symm ▸ isCompact_iUnion (fun U : S => originalCobleDVRSecond_preimage_affine_compact K v U.val)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
