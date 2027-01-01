import EPIPaperISexticOriginalCobleDVRSecondCanonicalOldRestrictIso
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! The actual canonical old-closure projection is an isomorphism
onto the original old scheme, by the original old affine cover of
regular pairs. No use of a replacement old surface or of the
centre-support set alone. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII TopologicalSpace
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev oldOpen (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  (originalCobleDVRSecondAffineOldOpen K v r.U).val

theorem originalCobleDVRSecondOldPairOpens_iSup :
    (⨆ r : OriginalCobleDVRSecondCentralPairIndex K v, oldOpen K v r) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨U,hU,hD,tτ,tg,hτ,hJ,hgτ,hτg⟩ :=
    originalCobleDVRSecondCenter_nativePair_every_old_point K v x
  let r : OriginalCobleDVRSecondCentralPairIndex K v := ⟨U,tτ,tg,hD,hτ,hJ,hgτ,hτg⟩
  exact Opens.mem_iSup.mpr ⟨r,hU⟩

theorem originalCobleDVRSecondOldClosureToOriginal_isIso :
    IsIso (originalCobleDVRSecondOldClosureToOriginal K v) := by
  let f := originalCobleDVRSecondOldClosureToOriginal K v
  have h : MorphismProperty.isomorphisms Scheme.{u} f :=
    (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
      (f := f) (oldOpen K v) (originalCobleDVRSecondOldPairOpens_iSup K v)).mpr
      (fun r => (MorphismProperty.isomorphisms.iff _).mpr
        (originalCobleDVRSecondOldClosureToOriginal_restrict_isIso_on_pair K v r))
  exact (MorphismProperty.isomorphisms.iff f).mp h

end EPIPaperISexticProj.E0AlgebraicSpecialization
