import EPIPaperISexticOriginalCobleDVRSecondEiCalibratedTargetScalar
import EPIPaperISexticOriginalCobleActualEiPhysicalContactCubicFieldValues
import EPIPaperISexticOriginalCobleActualEulerRawPrincipalFrames
import EPIPaperISexticOriginalCobleWCanonicalActualFramedPolynomialCells


/-! Scalar parameters for the prescribed-contact target on the same chart and finite Q.s cell.
These definitions specify the inputs to calibration and the paired-row argument. -/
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
namespace Stage18TargetNative
abbrev v := originalCobleDVRActualEulerCechArc K
abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
abbrev S := OriginalCobleGluedOldArm K
abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
abbrev hT₁ : (T K).val≤T₁ K :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s).ge
abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
abbrev p₀ := originalCobleGluedOldProjection K
abbrev l (i : Fin 10) := Limits.pullback.fst (p₀ K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
abbrev J := originalCobleOldExceptionalIdeal K
abbrev D₀ := originalCobleStrictTransformIdeal K
abbrev M (n : ℤ) := originalCobleOldNativePulledTwistInt K n
abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
abbrev B₀ (q : ℕ) (n : ℤ) := product ((D₀ K)^q) (product ((J K)^(2*q)) (M K n))
abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
abbrev n₀ (d : ℕ) := d%6
abbrev q (d : ℕ) := d/6
abbrev U_P := p₀ K ⁻¹ᵁ originalCobleSexticPowerFrameOpen K 0
abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
abbrev pCell : Cell.{u} := (⟨1⟩,⟨0⟩)
abbrev P₀ (d t : ℕ) : OriginalCobleActualWPolynomialFrameChart K (v K) d t :=
  originalCobleWCanonicalActualFramedPolynomialCell K d t pCell
abbrev C (i : Fin 10) (d t : ℕ) (b : Bool) :=
  originalCobleActualEulerPrescribedContactRefinement K d t (P₀ K d t) b i
abbrev idx (b : Bool) (i : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (idx b i)
abbrev pt (b : Bool) (i : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (idx b i)
abbrev H (b : Bool) (i : Fin 10) := paramPolynomial (RingHom.id K) (a K b i) (formA K)

structure Input (i : Fin 10) (d t : ℕ) (b : Bool) where
  G : OriginalCobleActualEulerPhysicalCommonData K
  F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i
  insertion : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d)
  sextic : B₀ K (q d) ((n₀ d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (n₀ d : ℤ)
  sextic_include : sextic.hom≫originalCobleOldNativePulledSexticPower K (q d) (n₀ d)=
    doubleProductι ((J K)^(2*q d)) ((D₀ K)^(q d)) (M K ((n₀ d : ℤ)+((6*q d : ℕ):ℤ)))
  plane : E K i ⟶ (U_P K).toScheme
  plane_over : plane≫(U_P K).ι=l K i
  contact : C K i d t b
  frame_raw : contact.r.targetFrame=nativeDirectSubopenFrame
    (contact.leT.trans (hT₁ K)) (B K d)
    (originalCobleActualSecondGammaAFiniteRawTargetFrame K d G.x G.hx)
  denominator_ne : branchPointEval K (a K b i) contact.data.d≠0
  point_le : (⊤ : (Spec (CommRingCat.of K)).Opens)≤
    (pt K b i)⁻¹ᵁ (f K i ⁻¹ᵁ contact.r.chart.A.val)

variable {i : Fin 10} {d t : ℕ} {b : Bool}
abbrev R (I : Input K i d t b) : (S₂ K).Opens := I.contact.r.chart.A.val
abbrev V (I : Input K i d t b) : (S K).Opens := j K ⁻¹ᵁ R K I
abbrev W (I : Input K i d t b) : (E K i).Opens := f K i ⁻¹ᵁ R K I
abbrev hT (I : Input K i d t b) := I.contact.leT.trans (hT₁ K)
abbrev hR (I : Input K i d t b) :=
  I.contact.leT.trans (original_Coble_actual_GammaA_corrected_g_over_first_open K (A₀ K) (Q K))
abbrev aR (I : Input K i d t b) : Γ(S₂ K,R K I) := (π K).appLE (U K).val (R K I) (hR K I) (α K)
abbrev aV (I : Input K i d t b) : Γ(S K,V K I) := (j K).app (R K I) (aR K I)
abbrev p (I : Input K i d t b) : Γ(S K,V K I)→+*Γ(E K i,W K I) := ((l K i).app (V K I)).hom
abbrev η (I : Input K i d t b) : Γ(E K i,W K I)→+*K :=
  actualFieldPointOpenCoeff (pt K b i) (W K I) I.point_le
abbrev ellE (I : Input K i d t b) : Γ(E K i,W K I) := originalCobleActualEiStructuralScalar K i (W K I) d
abbrev ell (d : ℕ) : K := originalCobleActualPlaneCutXzeroScalar K d
abbrev cR (I : Input K i d t b) : Γ(E K i,W K I) :=
  I.contact.r.chart.residue (Ideal.Quotient.mk
    (EPIPaperI.CobleWeightedActualCoefficientClasses.pairIdeal
      I.contact.r.chart.radius I.contact.r.chart.oldEquation) (aR K I))
abbrev eB (I : Input K i d t b) :=
  originalCobleActualEiCalibratedExtendingTargetIso K i d I.insertion I.sextic I.plane I.plane_over
abbrev s (I : Input K i d t b) : Γ(E K i,W K I) :=
  (eB K I).hom.app (W K I)
    (ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K i)).obj (B K d)) (W K I)
      (pullbackOpenFrame (f K i) (R K I) (B K d) I.contact.r.targetFrame))

def targetAssertion (I : Input K i d t b) : Prop :=
  η K I (s K I)=ell K d*((H K b i)^6)^(q d)

end Stage18TargetNative
end EPIPaperISexticProj.E0AlgebraicSpecialization
