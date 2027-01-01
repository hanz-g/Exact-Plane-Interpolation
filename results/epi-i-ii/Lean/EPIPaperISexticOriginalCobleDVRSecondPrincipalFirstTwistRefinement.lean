import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingTargetFrames
import EPIPaperISexticOriginalCobleDVRSecondGlobalPrincipalActualRestrictionRange
import EPIPaperISexticOriginalCobleDVRSecondPhysicalPrincipalContainments

/-! A point of a given genuine original second native principal chart
admits a smaller actual affine first-base chart carrying a frame of
the genuine first marked plane twist. The native second index is
the literal restriction of that same original row, and the point
stays in the restricted native principal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII TopologicalSpace
open EPIPaperI.CobleSecondBlowupChart AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev P (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
private abbrev L (d m : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K v d m
private abbrev R {U V : (F K v).affineOpens} (h : V≤U) (y : F K v) (hy : y∈V.val)
    (r : actualReesIndex (I K v U)) := originalCobleDVRSecondNativeRestrictedIndex K v h y hy r

theorem original_Coble_DVR_second_principal_refine_to_first_native_twist_frame
    (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) (x : X K v)
    (hx : x∈P K v U r) (d m : ℕ) :
    ∃ (V : (F K v).affineOpens) (h : V≤U) (hy : π K v x∈V.val),
      IsDomain Γ(F K v,V.val) ∧ Nonempty (O V.val.toScheme ≅ (L K v d m).restrict V.val.ι) ∧
      x∈P K v V (R K v h (π K v x) hy r) := by
  let y := π K v x
  have hy : y∈U.val := (original_Coble_second_principal_chart_over_actual_first_affine K v U r) hx
  obtain ⟨B,hBU,hyB,⟨e⟩⟩ :=
    originalCobleDVRFirstMarkedPlaneTwist_hasNativeCofinalFrames K v d m U.val y hy
  obtain ⟨V,hV,hyV,hVB⟩ := Opens.isBasis_iff_nbhd.mp (F K v).isBasis_affineOpens hyB
  let V' : (F K v).affineOpens := ⟨V,hV⟩
  have h : V'≤U := hVB.trans hBU
  let e' := restrictNativeFrame (L K v d m) (homOfLE hVB) e
  let s := R K v h y hyV r
  have hd := originalCobleDVRFirst_nonempty_affine_sections_domain K v V' y hyV
  have he := original_Coble_DVR_second_global_native_principal_range_restrict_eq K v h r s rfl
  have hxs : x∈P K v V' s :=
    (congrArg (fun H : (X K v).Opens => x∈H) he).mpr ⟨hyV,hx⟩
  exact ⟨V',h,hyV,hd,⟨e'⟩,hxs⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
