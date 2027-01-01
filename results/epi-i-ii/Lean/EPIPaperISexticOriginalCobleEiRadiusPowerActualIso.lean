import EPIPaperISexticOriginalCobleDVRSecondPulledFirstExceptionalPowerModule
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeCoefficientFrame
import EPIActualNativeIteratedIncludedIdealFrameValue
import EPIActualNativeIdealPowerGeneratorFrame
import EPIPaperISexticOriginalCobleEiChartRadiusRegularOld

/-! The weight-one line (and every actual power of it) on the SAME
old E_i uses the original physical radius, with no unknown unit.
The final pullback is of the actual ideal MODULE, not an image ideal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativePulledIdealGeneratorFrameBasis
open EPI.ActualNativePulledFrameUnit EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualRegularPrincipalClosedAffine
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i

def originalCobleEiRadiusPowerActualIso (i : Fin 10) (n : ℕ)
    (e : (Scheme.Modules.pullback (j K v)).obj ((J₂ K v)^n).sheaf ≅ ((J K)^n).sheaf) :
    (Scheme.Modules.pullback (f K v i)).obj ((J₂ K v)^n).sheaf ≅ (Scheme.Modules.pullback (p K i)).obj ((J K)^n).sheaf :=
  actualNativeIteratedIncludedIdealIso (j K v) (p K i) ((J₂ K v)^n) ((J K)^n) e

theorem original_coble_Ei_radius_power_actual_iso_reads_true_radius
    (i : Fin 10) (n : ℕ)
    (e : (Scheme.Modules.pullback (j K v)).obj ((J₂ K v)^n).sheaf ≅ ((J K)^n).sheaf)
    (he : e.hom ≫ ((J K)^n).sheafι = nativePulledIncludedIdeal (j K v) ((J₂ K v)^n))
    (r : C K v i)
    (hAff : IsAffineOpen ((j K v) ⁻¹ᵁ r.A.val))
    (hReg : IsRegular ((j K v).app r.A.val r.radius))
    (hOld : (J K).ideal (⟨(j K v) ⁻¹ᵁ r.A.val,hAff⟩ : (Old K).affineOpens) =
      Ideal.span (Set.singleton ((j K v).app r.A.val r.radius))) :
    let U : (Old K).affineOpens := ⟨(j K v) ⁻¹ᵁ r.A.val,hAff⟩
    let W := (f K v i) ⁻¹ᵁ r.A.val
    (originalCobleEiRadiusPowerActualIso K v i n e).hom.app W
      (ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K v i)).obj ((J₂ K v)^n).sheaf) W
        (pullbackOpenFrame (f K v i) r.A.val ((J₂ K v)^n).sheaf
          (originalCobleActualEiRadiusPowerFrame K v i r n))) =
      ambientCompatibleFrameSection ((Scheme.Modules.pullback (p K i)).obj ((J K)^n).sheaf) W
        (pullbackOpenFrame (p K i) U.val ((J K)^n).sheaf
          (actualNativeIdealPowerGeneratorFrame (J K) U ((j K v).app r.A.val r.radius) hReg hOld n)) := by
  let U : (Old K).affineOpens := ⟨(j K v) ⁻¹ᵁ r.A.val,hAff⟩
  let a := originalCobleActualEiRadiusPowerFrame K v i r n
  let b := actualNativeIdealPowerGeneratorFrame (J K) U ((j K v).app r.A.val r.radius) hReg hOld n
  have hR : IsRegular r.radius :=
    (original_coble_actual_Ei_chart_radius_generates_regularly_on_old K v i r).1
  have hA : a = actualNativeIdealPowerGeneratorFrame (J₂ K v) r.A r.radius hR r.radius_ideal n := rfl
  have ha : ((J₂ K v)^n).sheafι.app r.A.val (ambientCompatibleFrameSection ((J₂ K v)^n).sheaf r.A.val a) =
      r.radius^n := by
    rw [hA]
    exact actual_native_ideal_power_generator_frame_included_value (J₂ K v) r.A r.radius hR r.radius_ideal n
  have hb : ((J K)^n).sheafι.app U.val (ambientCompatibleFrameSection ((J K)^n).sheaf U.val b) =
      ((j K v).app r.A.val r.radius)^n :=
    actual_native_ideal_power_generator_frame_included_value (J K) U _ hReg hOld n
  have h : ((J K)^n).sheafι.app U.val (ambientCompatibleFrameSection ((J K)^n).sheaf U.val b) =
      (j K v).app r.A.val (((J₂ K v)^n).sheafι.app r.A.val
        (ambientCompatibleFrameSection ((J₂ K v)^n).sheaf r.A.val a)) :=
    hb.trans ((map_pow ((j K v).app r.A.val).hom r.radius n).symm.trans
      (congrArg ((j K v).app r.A.val).hom ha.symm))
  exact actual_native_iterated_included_ideal_frame_value (j K v) (p K i) ((J₂ K v)^n) ((J K)^n)
    e he r.A.val a b h

end EPIPaperISexticProj.E0AlgebraicSpecialization
