import EPIPaperISexticOriginalCobleActualEiPhysicalContactTargetFieldJoin

/-! The actual target-only half of the physical calibration at one
genuine chosen contact. The target uses the SAME actual global eB
and plane scalar; the normal uses the SAME common cubic and
global τ/cubic comparison. Give their exact actual field values. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeLaurentChartReadback EPI.ActualNativeDoubleProductImage
open EPI.ActualFieldPointRestrictScalar EPI.ActualAffinePolynomialCommonRefinement
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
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
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev hT₁ : (T K).val≤T₁ K :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s).ge
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev l (i : Fin 10) := Limits.pullback.fst (p₀ K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D₀ := originalCobleStrictTransformIdeal K
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev N := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev M (n : ℤ) := originalCobleOldNativePulledTwistInt K n
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev B₀ (q : ℕ) (n : ℤ) := product ((D₀ K)^q) (product ((J K)^(2*q)) (M K n))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev n₀ (d : ℕ) := d%6
private abbrev q (d : ℕ) := d/6
private abbrev U_P := p₀ K ⁻¹ᵁ originalCobleSexticPowerFrameOpen K 0
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev pCell : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t pCell
private abbrev C (i : Fin 10) (d t : ℕ) (b : Bool) :=
  originalCobleActualEulerPrescribedContactRefinement K d t (P₀ K d t) b i
private abbrev idx (b : Bool) (i : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (idx b i)
private abbrev D (b : Bool) (i : Fin 10) := originalCobleActualEulerBranchDenominator K (idx b i)
private abbrev pt (b : Bool) (i : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (idx b i)
private abbrev H (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)
private abbrev CValue {i : Fin 10} (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (b : Bool) :=
  F.κ*(originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)).eval (a K b i)/(H K b i)^3

theorem original_coble_actual_Ei_physical_contact_target_field_value
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (d t : ℕ)
    (A : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d))
    (e : B₀ K (q d) ((n₀ d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (n₀ d : ℤ))
    (he : e.hom≫originalCobleOldNativePulledSexticPower K (q d) (n₀ d)=
      doubleProductι ((J K)^(2*q d)) ((D₀ K)^(q d)) (M K ((n₀ d : ℤ)+((6*q d : ℕ):ℤ))))
    (aOld : E K i ⟶ (U_P K).toScheme) (haOld : aOld≫(U_P K).ι=l K i)
    (b : Bool) (r : C K i d t b)
    (hb : r.r.targetFrame=nativeDirectSubopenFrame (r.leT.trans (hT₁ K)) (B K d)
      (originalCobleActualSecondGammaAFiniteRawTargetFrame K d G.x G.hx))
    (hD : branchPointEval K (a K b i) r.data.d≠0)
    (hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ (f K i ⁻¹ᵁ r.r.chart.A.val)) :
    let R : (S₂ K).Opens := r.r.chart.A.val
    let W : (E K i).Opens := f K i ⁻¹ᵁ R
    let eB := originalCobleActualEiCalibratedExtendingTargetIso K i d A e aOld haOld
    let s : Γ(E K i,W) := eB.hom.app W
      (ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K i)).obj (B K d)) W
        (pullbackOpenFrame (f K i) R (B K d) r.r.targetFrame))
    let η := actualFieldPointOpenCoeff (pt K b i) W hV
    η s=originalCobleActualPlaneCutXzeroScalar K d*((H K b i)^6)^(q d) := by
  let I : Stage18TargetNative.Input K i d t b :=
    ⟨G,F,A,e,he,aOld,haOld,r,hb,hD,hV⟩
  exact actual_stage18_target_contact_field_join K I

end EPIPaperISexticProj.E0AlgebraicSpecialization
