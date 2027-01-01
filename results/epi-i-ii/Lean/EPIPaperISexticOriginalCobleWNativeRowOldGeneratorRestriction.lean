import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientNativeRestriction
import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowAffineRead
import EPIActualAffineOpenSpecReadRestriction

/-! The actual old τ/row generator restricts to the actual old
generator on the genuine smaller first affine native row of the
same second family. This uses the true original degree-one affine
square and literal native ratio restriction; no arbitrary unit or
independently chosen generator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev O (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondActualEveryNativeRowAffine K v U t).val
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (actualReesChart (I K v U) t)
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v
private abbrev ρ {U V : (F K v).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K v h).hom
private abbrev z := originalCobleDVRSecondActualEveryNativeRowOldGenerator K v
private abbrev E := originalCobleDVRSecondActualEveryNativeRowRead K v

theorem original_Coble_W_native_row_affine_restriction_le
    {U V : (F K v).affineOpens} (h : V≤U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val=s.val) : O K v V s≤O K v U t :=
  (original_Coble_DVR_second_global_principal_open_is_native_range K v V s).ge.trans
    ((original_Coble_DVR_second_global_principal_open_restriction_le K v h t s hs).trans
      (original_Coble_DVR_second_global_principal_open_is_native_range K v U t).le)

theorem original_Coble_W_native_row_old_generator_restriction
    {U V : (F K v).affineOpens} (h : V≤U)
    (t tτ : actualReesIndex (I K v U)) (s sτ : actualReesIndex (I K v V))
    (hs : ρ K v h t.val=s.val) (hτ : ρ K v h tτ.val=sτ.val) :
    let l := original_Coble_W_native_row_affine_restriction_le K v h t s hs
    (X K v).presheaf.map (homOfLE l).op (z K v U t tτ)=z K v V s sτ := by
  let l := original_Coble_W_native_row_affine_restriction_le K v h t s hs
  let ψ := originalCobleDVRSecondGlobalAmbientNativeRestrictionMap K v h t s hs
  let a₀ := a K v U t
  let a₁ := a K v V s
  have he : a₁=Spec.map ψ≫a₀ :=
    original_Coble_DVR_second_global_ambient_native_restriction_square K v h t s hs
  apply (E K v V s).injective
  have hRead := actual_affine_open_Spec_read_restriction a₀ a₁ ψ he
    (O K v U t) (O K v V s) rfl rfl l a₀.preimage_opensRange.ge a₁.preimage_opensRange.ge
    (z K v U t tτ)
  have hOld : E K v U t (z K v U t tτ) = reesChartRatio (I K v U) t tτ :=
    (E K v U t).apply_symm_apply _
  have hNew : E K v V s (z K v V s sτ) = reesChartRatio (I K v V) s sτ :=
    (E K v V s).apply_symm_apply _
  exact hRead.trans ((congrArg ψ.hom hOld).trans
    ((nativeReesChartRestriction_ratio (ρ K v h) (I K v U) (I K v V)
      (originalCobleDVRSecondCentre_restriction_eq K v h).le t s hs tτ sτ hτ).trans hNew.symm))
end EPIPaperISexticProj.E0AlgebraicSpecialization
