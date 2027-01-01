import EPIPaperISexticOriginalCobleDVRActualGammaACofinalOldTargetScalar
import EPIPaperISexticOriginalCobleActualEiXzeroStructuralScalar
import EPIPaperISexticOriginalCobleOldEiVarpiPhysicalFrame
import EPIActualNativePullbackOpenFrameIteratedValue

/-! The same actual global old target trivialization on each original E_i has coefficient the structural whole-plane ell_d times the actual closed residue of α^q. The same ell_d reads at both actual ordered contacts. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open EPI.ActualNativePulledFrameUnit EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeDoubleProductImage
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
namespace Stage9Native
abbrev v := originalCobleDVRActualEulerCechArc K
abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
abbrev T := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
abbrev S := OriginalCobleGluedOldArm K
abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
abbrev j := originalCobleDVRSecondCentralOldInclusion K (v K)≫originalCobleDVRSecondCentralToGlobal K (v K)
abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
abbrev p₀ := originalCobleGluedOldProjection K
abbrev l (i : Fin 10) := Limits.pullback.fst (p₀ K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
abbrev J := originalCobleOldExceptionalIdeal K
abbrev D := originalCobleStrictTransformIdeal K
abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
abbrev M (n : ℤ) := originalCobleOldNativePulledTwistInt K n
abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
abbrev B₀ (q : ℕ) (n : ℤ) := product ((D K)^q) (product ((J K)^(2*q)) (M K n))
abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i
abbrev U_P := p₀ K ⁻¹ᵁ originalCobleSexticPowerFrameOpen K 0
abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
abbrev n (d : ℕ) := d%6
abbrev q (d : ℕ) := d/6

structure Input (i : Fin 10) (d : ℕ) where
  insertion : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d)
  sextic : B₀ K (q d) ((n d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (n d : ℤ)
  sextic_include : sextic.hom≫originalCobleOldNativePulledSexticPower K (q d) (n d)=
    doubleProductι ((J K)^(2*q d)) ((D K)^(q d)) (M K ((n d : ℤ)+((6*q d : ℕ):ℤ)))
  plane : E K i ⟶ (U_P K).toScheme
  plane_over : plane≫(U_P K).ι=l K i
  chart : C K i
  hT : chart.A.val≤T K
  hR : chart.A.val≤p K ⁻¹ᵁ (U K).val
  frame : O chart.A.val.toScheme ≅ (B K d).restrict chart.A.val.ι
  frame_raw : frame=nativeDirectSubopenFrame hT (B K d) (originalCobleActualGammaARawTotalTargetFrame K d)

end Stage9Native
open Stage9Native

def originalCobleActualEiCalibratedExtendingTargetIso
    (i : Fin 10) (d : ℕ) (A : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d))
    (e : B₀ K (q d) ((n d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (n d : ℤ))
    (a : E K i ⟶ (U_P K).toScheme) (ha : a≫(U_P K).ι=l K i) :
    (Scheme.Modules.pullback (f K i)).obj (B K d) ≅ O (E K i) :=
  ((pullbackComp (l K i) (j K)).app (B K d)).symm ≪≫
    (Scheme.Modules.pullback (l K i)).mapIso (originalCobleActualOldExtendingCalibratedIso K d A e) ≪≫
      (originalCobleWholeOldEiPlaneFrameFromActualOpen K i (n d : ℤ) a ha).symm


namespace Stage9Native
variable {i : Fin 10} {d : ℕ}

abbrev R (I : Input K i d) : (X K).Opens := I.chart.A.val
abbrev V (I : Input K i d) : (S K).Opens := j K ⁻¹ᵁ R K I
abbrev W (I : Input K i d) : (E K i).Opens := f K i ⁻¹ᵁ R K I
abbrev hV (I : Input K i d) :=
  original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) (R K I) I.hR
abbrev hP (I : Input K i d) := (hV K I).trans (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))
abbrev aR (I : Input K i d) : Γ(X K,R K I) := (p K).appLE (U K).val (R K I) I.hR (α K)
abbrev aV (I : Input K i d) : Γ(S K,V K I) := (j K).app (R K I) (aR K I)
abbrev E₀ (I : Input K i d) := originalCobleActualOldExtendingCalibratedIso K d I.insertion I.sextic
abbrev E₁ (I : Input K i d) := originalCobleWholeOldEiPlaneFrameFromActualOpen K i (n d : ℤ) I.plane I.plane_over
abbrev L (d : ℕ) : (S K).Modules := (Scheme.Modules.pullback (j K)).obj (B K d)
abbrev N₀ (d : ℕ) : (S K).Modules := M K (n d : ℤ)
abbrev H (i : Fin 10) (d : ℕ) : (E K i).Modules := (Scheme.Modules.pullback (l K i)).obj (N₀ K d)
abbrev b₀ (I : Input K i d) := pullbackOpenFrame (j K) (R K I) (B K d) I.frame
abbrev b₁ (I : Input K i d) :=
  (originalCoblePulledSexticPowerFramedData K (p₀ K) (q d) (n d) 0 (V K I) (hP K I)).sourceFrame
abbrev oldS (I : Input K i d) : Γ(L K d,V K I) := ambientCompatibleFrameSection (L K d) (V K I) (b₀ K I)
abbrev oldT (I : Input K i d) : Γ(N₀ K d,V K I) := ambientCompatibleFrameSection (N₀ K d) (V K I) (b₁ K I)
abbrev pulledS (I : Input K i d) : Γ((Scheme.Modules.pullback (l K i)).obj (L K d),W K I) :=
  ambientCompatibleFrameSection ((Scheme.Modules.pullback (l K i)).obj (L K d)) (W K I)
    (pullbackOpenFrame (l K i) (V K I) (L K d) (b₀ K I))
abbrev pulledT (I : Input K i d) : Γ(H K i d,W K I) :=
  ambientCompatibleFrameSection (H K i d) (W K I) (pullbackOpenFrame (l K i) (V K I) (N₀ K d) (b₁ K I))
abbrev c (I : Input K i d) : Γ(E K i,W K I) := (l K i).app (V K I) (aV K I)
abbrev ellV (I : Input K i d) : Γ(S K,V K I) := originalCobleActualOldXzeroFrameScalarOn K (V K I) (hP K I) d
abbrev ellE (I : Input K i d) : Γ(E K i,W K I) := originalCobleActualEiStructuralScalar K i (W K I) d
abbrev residueC (I : Input K i d) : Γ(E K i,W K I) :=
  I.chart.residue (Ideal.Quotient.mk
    (EPIPaperI.CobleWeightedActualCoefficientClasses.pairIdeal I.chart.radius I.chart.oldEquation) (aR K I))
abbrev inputSection (I : Input K i d) :
    Γ((Scheme.Modules.pullback (f K i)).obj (B K d),W K I) :=
  ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K i)).obj (B K d)) (W K I)
    (pullbackOpenFrame (f K i) (R K I) (B K d) I.frame)
abbrev comparison (I : Input K i d) :=
  originalCobleActualEiCalibratedExtendingTargetIso K i d I.insertion I.sextic I.plane I.plane_over
abbrev pulledOldMap (I : Input K i d) := (Scheme.Modules.pullback (l K i)).map (E₀ K I).hom

def targetAssertion (I : Input K i d) : Prop :=
  (comparison K I).hom.app (W K I) (inputSection K I) = ellE K I*(residueC K I)^(q d)

end Stage9Native
end EPIPaperISexticProj.E0AlgebraicSpecialization
