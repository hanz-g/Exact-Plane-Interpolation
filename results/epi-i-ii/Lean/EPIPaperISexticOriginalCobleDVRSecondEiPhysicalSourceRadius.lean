import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeCoefficientFrame
import EPIPaperISexticOriginalCobleActualGammaAFirstOldIdealPowerFrame
import EPIActualNativePulledIncludedIdealSmallFrame
import EPIPaperISexticOriginalCobleDVRSecondPulledFirstExceptionalPowerModule

/-! The same-insertion source iso on the actual total family
takes the literal first J^t frame to the actual weighted radius
frame, whenever its radius is the literal pulled first element.
Its closed pullback to the original E_i preserves this SAME frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open EPI.ActualNativePulledFrameUnit EPI.ActualNativeRegularProductPullback
open EPI.ActualNativeRegularIdealPullback EPI.ActualRegularPrincipalClosedAffine
open EPI.ActualNativePulledIdealGeneratorFrameBasis
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev Q := originalCobleDVRFirstMarkedExceptionalIdeal K (v K)
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_physical_source_to_radius_value
    (A : D K) (hu : IsRegular (u K A)) (i : Fin 10) (t : ℕ) (r : C K i)
    (hR : r.A.val≤(p K)⁻¹ᵁ (U K A).val)
    (hr : r.radius = (p K).appLE (U K A).val r.A.val hR (u K A))
    (a : O r.A.val.toScheme ≅ (AS K t).restrict r.A.val.ι)
    (ha : a = restrictedPulledProductFrame (p K) ((Q K)^t).sheaf (U K A).val r.A.val hR
      (originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t))
    (e : AS K t ≅ ((J K)^t).sheaf)
    (he : e.hom ≫ ((J K)^t).sheafι = nativePulledIncludedIdeal (p K) ((Q K)^t)) :
    e.hom.app r.A.val (ambientCompatibleFrameSection (AS K t) r.A.val a) =
      ambientCompatibleFrameSection ((J K)^t).sheaf r.A.val
        (originalCobleActualEiRadiusPowerFrame K (v K) i r t) := by
  let a₀ := originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t
  let b := originalCobleActualEiRadiusPowerFrame K (v K) i r t
  have hReg : IsRegular r.radius :=
    affine_generator_regular_of_regular_principal_atlas (J K)
      (original_coble_actual_second_pulled_first_exceptional_regular_principal K (v K))
      r.A r.radius r.radius_ideal
  have hB : b = actualNativeIdealPowerGeneratorFrame (J K) r.A r.radius hReg r.radius_ideal t := rfl
  have hA : ((Q K)^t).sheafι.app (U K A).val
      (ambientCompatibleFrameSection ((Q K)^t).sheaf (U K A).val a₀) = (u K A)^t :=
    actual_native_ideal_power_generator_frame_included_value (Q K) (U K A) (u K A) hu
      (originalCobleDVRActualGammaAFrameRadius_generates K A) t
  have hB' : ((J K)^t).sheafι.app r.A.val
      (ambientCompatibleFrameSection ((J K)^t).sheaf r.A.val b) = r.radius^t := by
    rw [hB]
    exact actual_native_ideal_power_generator_frame_included_value (J K) r.A r.radius hReg r.radius_ideal t
  have hVal : ((J K)^t).sheafι.app r.A.val
      (ambientCompatibleFrameSection ((J K)^t).sheaf r.A.val b) =
      (p K).appLE (U K A).val r.A.val hR (((Q K)^t).sheafι.app (U K A).val
        (ambientCompatibleFrameSection ((Q K)^t).sheaf (U K A).val a₀)) := by
    rw [hA,hB',hr]
    exact (map_pow ((p K).appLE (U K A).val r.A.val hR).hom (u K A) t).symm
  rw [ha]
  exact actual_native_regular_pulled_ideal_same_insertion_small_frame_value (p K) ((Q K)^t) ((J K)^t)
    e he (U K A).val r.A.val hR a₀ b hVal

theorem original_coble_actual_Ei_physical_source_to_radius_closed_value
    (A : D K) (hu : IsRegular (u K A)) (i : Fin 10) (t : ℕ) (r : C K i)
    (hR : r.A.val≤(p K)⁻¹ᵁ (U K A).val)
    (hr : r.radius = (p K).appLE (U K A).val r.A.val hR (u K A))
    (a : O r.A.val.toScheme ≅ (AS K t).restrict r.A.val.ι)
    (ha : a = restrictedPulledProductFrame (p K) ((Q K)^t).sheaf (U K A).val r.A.val hR
      (originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t))
    (e : AS K t ≅ ((J K)^t).sheaf)
    (he : e.hom ≫ ((J K)^t).sheafι = nativePulledIncludedIdeal (p K) ((Q K)^t)) :
    let T := f K i ⁻¹ᵁ r.A.val
    ((pullback (f K i)).mapIso e).hom.app T
      (ambientCompatibleFrameSection (originalCobleExtendingWeightedNativeSourceOnEi K (v K) i t) T
        (originalCobleActualEiWeightedNativeSourceFrame K (v K) i t r a)) =
      ambientCompatibleFrameSection ((pullback (f K i)).obj ((J K)^t).sheaf) T
        (pullbackOpenFrame (f K i) r.A.val ((J K)^t).sheaf
          (originalCobleActualEiRadiusPowerFrame K (v K) i r t)) := by
  let T := f K i ⁻¹ᵁ r.A.val
  let b := originalCobleActualEiRadiusPowerFrame K (v K) i r t
  let s := ambientCompatibleFrameSection (AS K t) r.A.val a
  let m := (pullback (f K i)).map e.hom
  have hval := original_coble_actual_Ei_physical_source_to_radius_value K A hu i t r hR hr a ha e he
  calc
    _ = m.app T (actualNativePullSection (f K i) (AS K t) r.A.val s) :=
      congrArg (m.app T).hom (actual_pullback_open_frame_ambient_section (f K i) r.A.val (AS K t) a)
    _ = actualNativePullSection (f K i) ((J K)^t).sheaf r.A.val (e.hom.app r.A.val s) :=
      actual_native_pull_section_map (f K i) e.hom r.A.val s
    _ = actualNativePullSection (f K i) ((J K)^t).sheaf r.A.val
        (ambientCompatibleFrameSection ((J K)^t).sheaf r.A.val b) :=
      congrArg (actualNativePullSection (f K i) ((J K)^t).sheaf r.A.val) hval
    _ = _ := (actual_pullback_open_frame_ambient_section (f K i) r.A.val ((J K)^t).sheaf b).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
