import EPIPaperISexticOriginalCobleDVRActualGammaACorrectedTauRowRead
import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowNormalFrames
import EPIPaperISexticOriginalCobleDVRSecondActualOldGammaImageFrame
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeCoefficientFrame
import EPIActualNativeIncludedIdealDirectSubopen

/-! The prescribed cofinal weighted chart keeps the literal native
τ-normalized ambient W/old pair and its literal old Γ image frame.
The ambient old frame has included value exactly r.oldEquation
and the Γ frame is read from the SAME first Q.s. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev B (A : D K) (Q : Q₀ K A) := CommRingCat.of (actualReesChart (I K A) Q.s)
private abbrev pair (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAFiniteCentralPair K A Q
private abbrev T (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K) (pair K A Q)
private abbrev g (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K A) Q.s
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev G := (originalCobleDVRSecondGlobalWToSecond K (v K)).ker
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev H := originalCobleStrictTransformIdeal K
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev hτ (A : D K) (Q : Q₀ K A) : Q.t.val=originalCobleDVRSecondAffineTau K (v K) (U K A) := Q.ht
private abbrev aT (A : D K) (Q : Q₀ K A) :=
  originalCobleDVRSecondActualEveryNativeRowExceptionalFrame K (v K) (U K A) Q.s Q.t (hτ K A Q)
private abbrev bT (A : D K) (Q : Q₀ K A) :=
  originalCobleDVRSecondActualEveryNativeRowOldFrame K (v K) (U K A) Q.s Q.t (hτ K A Q)

def originalCobleActualEiPrescribedTauExceptionalFrame
    (A : D K) (Q : Q₀ K A) (i : Fin 10) (r : C K i) (hT : r.A.val≤(T K A Q).val) :
    O r.A.val.toScheme ≅ (G K).sheaf.restrict r.A.val.ι :=
  nativeDirectSubopenFrame hT (G K).sheaf (aT K A Q)

def originalCobleActualEiPrescribedTauOldFrame
    (A : D K) (Q : Q₀ K A) (i : Fin 10) (r : C K i) (hT : r.A.val≤(T K A Q).val) :
    O r.A.val.toScheme ≅ (V K).sheaf.restrict r.A.val.ι :=
  nativeDirectSubopenFrame hT (V K).sheaf (bT K A Q)

def originalCobleActualEiPrescribedTauGammaFrame
    (A : D K) (Q : Q₀ K A) (i : Fin 10) (r : C K i) (hT : r.A.val≤(T K A Q).val) :
    O ((j K)⁻¹ᵁ r.A.val).toScheme ≅ (H K).sheaf.restrict ((j K)⁻¹ᵁ r.A.val).ι :=
  originalActualOldGammaImageFrame K (v K) r.A.val
    (originalCobleActualEiPrescribedTauExceptionalFrame K A Q i r hT)

theorem original_coble_actual_Ei_prescribed_tau_frame_values
    (A : D K) (Q : Q₀ K A) (w : Γ(X K,(T K A Q).val))
    (hRead : ∀ h : (⊤ : (Spec (B K A Q)).Opens)≤(g K A Q)⁻¹ᵁ (T K A Q).val,
      (Scheme.ΓSpecIso (B K A Q)).hom ((g K A Q).appLE (T K A Q).val ⊤ h w) =
        reesChartRatio (I K A) Q.s Q.t)
    (i : Fin 10) (r : C K i) (hT : r.A.val≤(T K A Q).val)
    (hr : r.oldEquation=(X K).presheaf.map (homOfLE hT).op w) :
    let a := originalCobleActualEiPrescribedTauExceptionalFrame K A Q i r hT
    let b := originalCobleActualEiPrescribedTauOldFrame K A Q i r hT
    let c := originalCobleActualEiPrescribedTauGammaFrame K A Q i r hT
    let hP := (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K A) Q.s).ge.trans
      (original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) Q.s)
    let x : Γ(X K,r.A.val) := (G K).sheafι.app r.A.val (ambientCompatibleFrameSection (G K).sheaf r.A.val a)
    let y : Γ(X K,r.A.val) := (V K).sheafι.app r.A.val (ambientCompatibleFrameSection (V K).sheaf r.A.val b)
    x*y=(X K).presheaf.map r.A.val.leTop.op (originalCobleDVRSecondGlobalParameter K (v K)) ∧
      y=r.oldEquation ∧
      x=(p K).appLE (U K A).val r.A.val (hT.trans hP) Q.s.val ∧
      (H K).sheafι.app ((j K)⁻¹ᵁ r.A.val)
        (ambientCompatibleFrameSection (H K).sheaf ((j K)⁻¹ᵁ r.A.val) c)=(j K).app r.A.val x := by
  let a := aT K A Q
  let b := bT K A Q
  let ρ := (X K).presheaf.map (homOfLE hT).op
  have hRow := original_coble_actual_GammaA_corrected_tau_row_generators K A Q w hRead
  have hs := original_actual_every_native_row_ambient_frame_included_values K (v K) (U K A) Q.s Q.t (hτ K A Q)
  let x : Γ(X K,(T K A Q).val) := (G K).sheafι.app (T K A Q).val
    (ambientCompatibleFrameSection (G K).sheaf (T K A Q).val a)
  let y : Γ(X K,(T K A Q).val) := (V K).sheafι.app (T K A Q).val
    (ambientCompatibleFrameSection (V K).sheaf (T K A Q).val b)
  have hProd : x*y=(X K).presheaf.map (T K A Q).val.leTop.op (originalCobleDVRSecondGlobalParameter K (v K)) :=
    (mul_comm x y).trans (original_actual_every_native_row_ambient_normal_product K (v K) (U K A) Q.s Q.t (hτ K A Q))
  refine ⟨actual_native_included_ideal_pair_product_direct_subopen (G K) (V K) hT a b
    (originalCobleDVRSecondGlobalParameter K (v K)) hProd,?_,?_,?_⟩
  · exact (actual_native_included_ideal_direct_subopen_value (V K) hT b).trans
      ((congrArg ρ.hom (hs.1.trans hRow.1.symm)).trans hr.symm)
  · let hP := (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K A) Q.s).ge.trans
      (original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) Q.s)
    have hComp := ConcreteCategory.congr_hom ((p K).appLE_map hP (homOfLE hT).op) Q.s.val
    exact (actual_native_included_ideal_direct_subopen_value (G K) hT a).trans
      ((congrArg ρ.hom (hs.2.trans hRow.2)).trans hComp)
  · exact original_actual_old_Gamma_image_frame_inclusion K (v K) r.A.val
      (originalCobleActualEiPrescribedTauExceptionalFrame K A Q i r hT)

end EPIPaperISexticProj.E0AlgebraicSpecialization
