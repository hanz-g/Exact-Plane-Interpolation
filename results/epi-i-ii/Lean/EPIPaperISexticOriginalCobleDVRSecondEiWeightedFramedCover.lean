import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeCoefficientFrame
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingTargetFrames

/-! Cofinal actual affines along each actual original E_i that
carry the real weighted pair and both real extending module
frames, all on the very same total scheme. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

structure OriginalCobleActualEiWeightedFramedChart (i : Fin 10) (d q t : ℕ) where
  chart : OriginalCobleActualEiWeightedChart K v i
  sourceFrame : O chart.A.val.toScheme ≅ (A K v t).restrict chart.A.val.ι
  targetFrame : O chart.A.val.toScheme ≅ (B K v d q).restrict chart.A.val.ι

theorem exists_original_coble_actual_Ei_weighted_framed_chart
    (i : Fin 10) (d q t : ℕ) (T : (Y K v).Opens) (x : E K i)
    (hx : originalCobleActualEiToSecond K v i x ∈ T) :
    ∃ r : OriginalCobleActualEiWeightedFramedChart K v i d q t,
      r.chart.A.val ≤ T ∧ originalCobleActualEiToSecond K v i x ∈ r.chart.A.val := by
  let y := originalCobleActualEiToSecond K v i x
  obtain ⟨U,hUT,hU,⟨a⟩⟩ := originalCobleDVRSecondExtendingSource_hasNativeCofinalFrames K v t T y hx
  obtain ⟨V,hVU,hV,⟨b⟩⟩ := originalCobleDVRSecondExtendingTarget_hasNativeCofinalFrames K v d q U y hU
  obtain ⟨r,hrV,hr⟩ := exists_original_coble_actual_Ei_weighted_chart K v i V x hV
  exact ⟨⟨r,restrictNativeFrame (A K v t) (homOfLE (hrV.trans hVU)) a,
    restrictNativeFrame (B K v d q) (homOfLE hrV) b⟩,hrV.trans (hVU.trans hUT),hr⟩

theorem exists_original_coble_Ei_weighted_framed_open_cover (i : Fin 10) (d q t : ℕ) :
    ∃ C : E K i → OriginalCobleActualEiWeightedFramedChart K v i d q t,
      (⨆ y : E K i, originalCobleActualEiToSecond K v i ⁻¹ᵁ (C y).chart.A.val) = ⊤ := by
  classical
  have h (x : E K i) : ∃ r : OriginalCobleActualEiWeightedFramedChart K v i d q t,
      x ∈ originalCobleActualEiToSecond K v i ⁻¹ᵁ r.chart.A.val := by
    obtain ⟨r,_,hr⟩ := exists_original_coble_actual_Ei_weighted_framed_chart K v i d q t ⊤ x (Opens.mem_top _)
    exact ⟨r,(Scheme.Hom.mem_preimage _).mpr hr⟩
  choose C hC using h
  exact ⟨C,top_unique (fun x _ => Opens.mem_iSup.mpr ⟨x,hC x⟩)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
