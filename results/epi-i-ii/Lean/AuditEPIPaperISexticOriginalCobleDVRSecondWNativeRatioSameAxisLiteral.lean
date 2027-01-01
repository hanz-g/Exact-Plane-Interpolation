import EPIPaperISexticOriginalCobleDVRSecondWNativeRatioSameAxis
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion
theorem literal_same_axis_original_W_ratio_restricts_to_one
    (U : (originalCobleDVRFirstGlued K v).affineOpens)
    (t s : actualReesIndex ((originalCobleDVRSecondCenter K v).ideal U))
    (h : s.val-t.val ∈ ((originalCobleDVRSecondCenter K v).ideal U)^2)
    (S : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K v).Opens)
    (l : S ≤ originalCobleDVRSecondGlobalWToSecond K v ⁻¹ᵁ
      originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s) :
    ((OriginalCobleDVRSecondGlobalExceptionalOverGamma K v).homOfLE l).appTop
      (originalCobleWNativeOverlapRatioElementData K v U t s).closed = (1 : Γ(S.toScheme,⊤)) :=
  (congrArg (((OriginalCobleDVRSecondGlobalExceptionalOverGamma K v).homOfLE l).appTop.hom)
    (original_Coble_W_native_ratio_element_same_axis_one K v U t s h)).trans (map_one _)
end EPIPaperISexticProj.E0AlgebraicSpecialization
