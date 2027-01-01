import EPIPaperISexticOriginalCobleDVRSecondEiPhysicalSourceRadius
import EPIPaperISexticOriginalCobleActualEulerRawSourceNestedFrame

/-! Join the two actual native frame identities in the variable
    raw principal chart, where the original index, radius and first
    source frame share the same types literally. The existing
    geometric fibre-radius trace is an input in its native form,
    not a new chosen scalar, corrected-open data or native_read
    theorem. This statement does not specialize G, Q or a framed
    chart record; it is usable at any actual cofinal chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeRegularProductPullback
open EPI.ActualNativeLaurentChartReadback EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev T₁ (A : D K) (q : actualReesIndex (I K A)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A) q).val
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev J₀ := originalCobleDVRFirstMarkedExceptionalIdeal K (v K)
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_raw_source_closed_radius_value_of_actual_trace
    (A : D K) (hu : IsRegular (u K A)) (q : actualReesIndex (I K A))
    (i : Fin 10) (t : ℕ) (r : C K i) (hS : r.A.val≤T₁ K A q)
    (hR : r.A.val≤(π K)⁻¹ᵁ (U K A).val)
    (hr : r.radius=(π K).appLE (U K A).val r.A.val hR (u K A))
    (a : O r.A.val.toScheme ≅ (AS K t).restrict r.A.val.ι)
    (ha : a=nativeDirectSubopenFrame hS (AS K t)
      (originalCobleActualSecondRawPhysicalSourceFrame K A hu q t))
    (e : AS K t ≅ ((J K)^t).sheaf)
    (he : e.hom≫((J K)^t).sheafι=nativePulledIncludedIdeal (π K) ((J₀ K)^t)) :
    let W := f K i ⁻¹ᵁ r.A.val
    ((pullback (f K i)).mapIso e).hom.app W
      (ambientCompatibleFrameSection (originalCobleExtendingWeightedNativeSourceOnEi K (v K) i t) W
        (originalCobleActualEiWeightedNativeSourceFrame K (v K) i t r a)) =
      ambientCompatibleFrameSection ((pullback (f K i)).obj ((J K)^t).sheaf) W
        (pullbackOpenFrame (f K i) r.A.val ((J K)^t).sheaf
          (originalCobleActualEiRadiusPowerFrame K (v K) i r t)) := by
  have ha' := ha.trans (original_coble_actual_native_raw_source_nested_frame K A hu q t
    r.A.val hS)
  exact original_coble_actual_Ei_physical_source_to_radius_closed_value K A hu i t r
    hR hr a ha' e he
end EPIPaperISexticProj.E0AlgebraicSpecialization
