import EPIPaperISexticOriginalCobleActualWRawPhysicalSourceCanonical
import EPIPaperISexticOriginalCobleWCanonicalGammaAFiniteRawTargetScalarCoefficient
import EPIActualNativeComparedPulledHomCoefficient
import EPIActualNativeHomCoefficientSameSourceTargetScalar

/-! The literal canonical finite Euler Hom coefficient on the actual original chosen Γ_A native principal open equals the raw total-family coefficient multiplied by the same structural λ_d and the actual H^d. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualHorizontalPullbackFrame
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev U₀ := originalCobleDVRSecondAffineOldOpen K (v K) (U K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev g := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev V := a K ⁻¹ᵁ (U₀ K).val
private abbrev V' := originalCobleActualGammaABinaryPhysicalOpen K (A₀ K)
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K)
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The exact native over-site restricted coefficient is the direct
    subopen restricted coefficient: combine the two already proved
    native frame identities before specializing to the actual W
    pullback modules. No rewriting across distinct module abbrevs. -/
private theorem stage14_over_site_Hom_coefficient_restrict
    {X : Scheme.{u}} {A B : X.Modules} (m : A ⟶ B)
    {U V : X.Opens} (h : U ≤ V)
    (a : O V.toScheme ≅ A.restrict V.ι) (b : O V.toScheme ≅ B.restrict V.ι) :
    ambientNativeHomFrameCoefficient m U
      (restrictNativeFrame A (homOfLE h) a) (restrictNativeFrame B (homOfLE h) b) =
      X.presheaf.map (homOfLE h).op (ambientNativeHomFrameCoefficient m V a b) := by
  have ha := over_site_and_direct_native_subopen_frame_eq h A a
  have hb := over_site_and_direct_native_subopen_frame_eq h B b
  exact (congrArg (fun a' => ambientNativeHomFrameCoefficient m U a'
      (restrictNativeFrame B (homOfLE h) b)) ha).trans
    ((congrArg (fun b' => ambientNativeHomFrameCoefficient m U
      (nativeDirectSubopenFrame h A a) b') hb).trans
      (actual_native_ambient_Hom_coefficient_restrict m h a b))

theorem original_Coble_W_canonical_GammaA_finite_raw_Hom_scalar_coefficient_and_unit (d t : ℕ)
    (x : F K) (hx : x ∈ (U K).val) (hu : IsRegular (u K))
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K = originalCobleGammaConormalAChart K)
    (m : AS K t ⟶ BS K d) :
    let D := originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx
    let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K (A₀ K) e he
    let H := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
    let hT' := D.inNative.trans (original_Coble_actual_W_native_arm_over_GammaA_physical K (A₀ K) (Q K).s).2
    let k : Γ(W K,D.physical) :=
      ((originalCobleSecondWToK K (v K)).appLE ⊤ D.physical le_top
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d)) *
          (b K).appLE (V' K) D.physical hT' (H^d))
    (W K).presheaf.map (homOfLE D.inCell).op
      (ambientNativeHomFrameCoefficient ((AW K).map m) (C K (v K) (z K) p₀)
        (sourceFrame K (v K) (z K) t p₀) (originalCobleWCanonicalActualTargetFrames K d p₀)) =
      (f K).appLE (T₁ K) D.physical D.inNative
        (ambientNativeHomFrameCoefficient m (T₁ K)
          (originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t)
          (originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx)) *
      k ∧ IsUnit k := by
  let D := originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx
  let T := D.physical
  let hV := original_Coble_actual_GammaA_old_physical_open_le_plane_Xzero K (A₀ K)
  let hT₀ := D.inNative.trans (original_Coble_actual_W_native_arm_over_GammaA_physical K (A₀ K) (Q K).s).1
  let hT' := D.inNative.trans (original_Coble_actual_W_native_arm_over_GammaA_physical K (A₀ K) (Q K).s).2
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K (A₀ K) e he
  let H := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
  let k : Γ(W K,T) := (originalCobleSecondWToK K (v K)).appLE ⊤ T le_top
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d)) *
        (b K).appLE (V' K) T hT' (H^d)
  let a₀ := originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t
  let b₀ := originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx
  let a' := originalCobleActualWRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t T D.inNative
  let b' := originalCobleActualWCanonicalGammaAFiniteRawTargetFrame K d x hx
  let a₁ := restrictNativeFrame (A K (v K) t) (homOfLE D.inCell) (sourceFrame K (v K) (z K) t p₀)
  let b₁ := restrictNativeFrame (B K (v K) d) (homOfLE D.inCell) (originalCobleWCanonicalActualTargetFrames K d p₀)
  let mW := (AW K).map m
  have ha : a' = a₁ :=
    original_Coble_actual_W_raw_physical_source_frame_is_canonical K (A₀ K) hu e he (Q K).s t T D.inNative D.inCell
  have hb : ambientCompatibleFrameSection (B K (v K) d) T b' = k •
      ambientCompatibleFrameSection (B K (v K) d) T b₁ :=
    original_Coble_W_canonical_GammaA_finite_raw_target_scalar_coefficient K d x hx hV e he hT₀ hT'
  have hRaw : ambientNativeHomFrameCoefficient mW T a' b' =
      (f K).appLE (T₁ K) T D.inNative (ambientNativeHomFrameCoefficient m (T₁ K) a₀ b₀) :=
    actual_native_compared_pulled_Hom_coefficient (f K) (AW K) (originalCobleActualWClosedPullbackViaAmbient K)
      m (T₁ K) T D.inNative a₀ b₀
  have hCal := actual_native_ambient_Hom_coefficient_same_source_calibrated_target
    mW T a' a₁ b' b₁ k ha hb
  have hRestrict := stage14_over_site_Hom_coefficient_restrict mW D.inCell
    (sourceFrame K (v K) (z K) t p₀) (originalCobleWCanonicalActualTargetFrames K d p₀)
  exact ⟨hRestrict.symm.trans (hCal.1.trans (congrArg (·*k) hRaw)),hCal.2⟩

set_option linter.defProp false in
def original_Coble_W_canonical_GammaA_finite_raw_Hom_scalar_coefficient (d t : ℕ)
    (x : F K) (hx : x ∈ (U K).val) (hu : IsRegular (u K))
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K = originalCobleGammaConormalAChart K)
    (m : AS K t ⟶ BS K d) :=
  (original_Coble_W_canonical_GammaA_finite_raw_Hom_scalar_coefficient_and_unit K d t x hx hu e he m).1

end EPIPaperISexticProj.E0AlgebraicSpecialization
