import EPIPaperISexticOriginalCobleWholeOldEiPlaneTwistCanonicalFrame
import EPIPaperISexticOriginalCobleOldDoubleProductSexticIso
import EPIActualNativeFactorOpenGlobalFrameSmaller
import EPIActualNativeSmallerOpenPullbackFrameAmbientSection

/-! The actual whole E_i plane-coordinate frame is exactly the
same local source frame of the original F^q common-insertion
comparison, on each genuine old smaller affine over A. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePulledFrameUnit
open EPI.ActualNativePullbackSections EPI.ActualSmallerOpenPullbackFrame
open EPI.ActualNativeFramedScalarData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev S := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (π K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev P := originalCobleSexticPowerFrameOpen K 0
private abbrev U := (π K)⁻¹ᵁ P K
private abbrev M (n : ℕ) := originalCobleOldNativePulledTwistInt K (n : ℤ)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_varpi_physical_frame_value
    (i : Fin 10) (q n : ℕ) (a : E K i ⟶ (U K).toScheme) (ha : a≫(U K).ι=p K i)
    (V : (S K).Opens) (hV : V≤U K) :
    let W := (p K i)⁻¹ᵁ V
    (originalCobleWholeOldEiPlaneFrameFromActualOpen K i (n : ℤ) a ha).hom.app W (1 : Γ(E K i,W)) =
      ambientCompatibleFrameSection ((Scheme.Modules.pullback (p K i)).obj (M K n)) W
        (pullbackOpenFrame (p K i) V (M K n)
          (originalCoblePulledSexticPowerFramedData K (π K) q n 0 V hV).sourceFrame) := by
  let e := originalCobleOld_pulled_plane_twist_chart_iso K (n : ℤ) 0
  let b := (originalCoblePulledSexticPowerFramedData K (π K) q n 0 V hV).sourceFrame
  let N := Proj.twistingSheaf (planeGrade K) (n : ℤ)
  let e₀ := originalCobleSexticPowerTwistFrame K (n : ℤ) 0
  have hb : ambientCompatibleFrameSection (M K n) V b =
      (M K n).presheaf.map (homOfLE hV).op (ambientCompatibleFrameSection (M K n) (U K) e) := by
    have h₁ := actual_smaller_open_pullback_frame_ambient_section (π K) (P K) V hV N e₀
    have h₂ := actual_pullback_open_frame_ambient_section (π K) (P K) N e₀
    exact h₁.trans (congrArg ((M K n).presheaf.map (homOfLE hV).op).hom h₂.symm)
  have hAll : (⊤ : (E K i).Opens)≤(p K i)⁻¹ᵁ U K := by
    intro x _
    exact (Scheme.Hom.mem_preimage (p K i)).mpr (original_coble_whole_old_Ei_over_actual_plane_A K i x)
  exact actual_native_factor_open_global_frame_value_smaller (p K i) (U K) V hV a ha (M K n) e hAll b hb

end EPIPaperISexticProj.E0AlgebraicSpecialization
