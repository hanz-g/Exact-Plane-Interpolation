import EPIPaperISexticOriginalCobleActualEiPhysicalCubicCalibrationData
import EPIPaperISexticOriginalCobleActualEiWeightOneCubicValue
import EPIPaperISexticOriginalCobleActualEulerPhysicalCommonData

/-! Exact local native old normal-frame proposition at a genuine actual
weighted chart, without the finite polynomial-cell telescope. It fixes
the same cubic, tau comparison and radius comparison of the actual E_i.
This declaration alone is only a proposition schema. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeLaurentChartReadback
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev l (i : Fin 10) := pullback.fst (p₀ K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev N := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i

def OriginalCobleActualEiPhysicalNormalLocalFrameAssertion
    (i : Fin 10) (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (r : C K i) (hT : r.A.val≤(T K).val) : Prop :=
  let R := r.A.val
  let V : (S K).Opens := j K ⁻¹ᵁ R
  let W : (E K i).Opens := f K i ⁻¹ᵁ R
  let hR := hT.trans (original_Coble_actual_GammaA_corrected_g_over_first_open K (A₀ K) (Q K))
  let hP := (original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) R hR).trans
    (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))
  let X : (E K i).Modules := (Scheme.Modules.pullback (f K i)).obj (N K).sheaf
  let Y : (E K i).Modules := (Scheme.Modules.pullback (f K i)).obj ((J₂ K)^2).sheaf
  let bN : O W.toScheme ≅ X.restrict W.ι := pullbackOpenFrame (f K i) R (N K).sheaf
    (generatorOpenIso (N K) r.A r.oldEquation r.old_regular.left r.old_ideal R le_rfl)
  let bY : O W.toScheme ≅ Y.restrict W.ι := pullbackOpenFrame (f K i) R ((J₂ K)^2).sheaf
    (originalCobleActualEiRadiusPowerFrame K (v K) i r 2)
  let eN : X ≅ Y := originalCobleActualEiCalibratedWeightOneIso K (v K) i F.eNorm F.radiusIso
  ∃ bUnit : (Γ(S K,V))ˣ,
    (↑bUnit : Γ(S K,V))=(j K).app R ((π K).appLE (U K).val R hR (α K)) *
      (originalCobleOldPulledCubicCoefficient K F.c 0 V hP)^2 ∧
    (let s : Γ(E K i,W) := (l K i).app V (↑bUnit⁻¹ : Γ(S K,V))
     eN.hom.app W (ambientCompatibleFrameSection X W bN) =
       s • ambientCompatibleFrameSection Y W bY)

end EPIPaperISexticProj.E0AlgebraicSpecialization
