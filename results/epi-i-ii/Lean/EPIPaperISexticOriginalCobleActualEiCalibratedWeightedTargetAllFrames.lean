import EPIPaperISexticOriginalCobleActualEiCalibratedNormalPowerFrames
import EPIActualNativeNestedTensorTrivialLeftScalar
import EPIActualNativePulledIdealPowerSumToIndexFrames

/-! One global actual weighted target comparison to the SAME total
radius^t line. The actual trivialized old extending frame gives s,
the actual normal-versus-radius weight-one gives n, and the literal
nested tensor raw frame gives s*n^k. No contact-dependent choice of iso. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativeRegularIdealPullback EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev W (i : Fin 10) (r : C K v i) := f K v i ⁻¹ᵁ r.A.val
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev M (i : Fin 10) (d q : ℕ) : (E K i).Modules := (pullback (f K v i)).obj (B K v d q)
private abbrev N (i : Fin 10) (k : ℕ) : (E K i).Modules := (pullback (f K v i)).obj ((V K v)^k).sheaf
private abbrev R (i : Fin 10) (l : ℕ) : (E K i).Modules := (pullback (f K v i)).obj ((J K v)^l).sheaf
private abbrev T (i : Fin 10) (d q t k : ℕ) := originalCobleExtendingWeightedNativeTargetOnEi K v i d q t k
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev radiusFrame (i : Fin 10) (r : C K v i) (n : ℕ) :=
  pullbackOpenFrame (f K v i) r.A.val ((J K v)^n).sheaf (originalCobleActualEiRadiusPowerFrame K v i r n)

theorem original_coble_actual_Ei_calibrated_weighted_target_all_frames
    (i : Fin 10) (d q t k : ℕ) (hk : 2*k≤t)
    (eB : M K v i d q≅O (E K i)) (eN : (pullback (f K v i)).obj (V K v).sheaf ≅ R K v i 2) :
    ∃ eT : T K v i d q t k ≅ R K v i t,
      ∀ (r : C K v i) (b : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι)
        (s n : Γ(E K i,W K v i r)),
        eB.hom.app (W K v i r) (ambientCompatibleFrameSection (M K v i d q) (W K v i r)
          (pullbackOpenFrame (f K v i) r.A.val (B K v d q) b))=s →
        eN.hom.app (W K v i r)
          (ambientCompatibleFrameSection ((pullback (f K v i)).obj (V K v).sheaf) (W K v i r)
            (pullbackOpenFrame (f K v i) r.A.val (V K v).sheaf
              (generatorOpenIso (V K v) r.A r.oldEquation r.old_regular.left r.old_ideal r.A.val le_rfl))) =
          n • ambientCompatibleFrameSection (R K v i 2) (W K v i r) (radiusFrame K v i r 2) →
        eT.hom.app (W K v i r) (ambientCompatibleFrameSection (T K v i d q t k) (W K v i r)
          (originalCobleActualEiWeightedNativeTargetFrame K v i d q t k r b)) =
          (s*n^k) • ambientCompatibleFrameSection (R K v i t) (W K v i r) (radiusFrame K v i r t) := by
  have hJ := original_coble_actual_second_pulled_first_exceptional_regular_principal K v
  obtain ⟨gN,hN⟩ := original_coble_actual_Ei_calibrated_normal_power_frames K v i eN k
  obtain ⟨gS,hS⟩ := actual_native_pulled_ideal_power_sum_to_index_on_all_frames (f K v i) (J K v) hJ
    (t-2*k) (2*k) t (Nat.sub_add_cancel hk)
  let g := actualNativeNestedTensorTrivialLeftIso eB gN gS
  refine ⟨g,?_⟩
  intro r b s n hB hN₁
  let U := W K v i r
  let a := pullbackOpenFrame (f K v i) r.A.val (B K v d q) b
  let b₀ := radiusFrame K v i r (t-2*k)
  let c₀ := pullbackOpenFrame (f K v i) r.A.val ((V K v)^k).sheaf
    (originalCobleActualEiOldPowerFrame K v i r k)
  let d₀ := radiusFrame K v i r (2*k)
  let w₀ := radiusFrame K v i r t
  have hr := (original_coble_actual_Ei_chart_radius_generates_regularly_on_old K v i r).1
  have hNₖ := hN r n hN₁
  have hPair := actual_native_open_tensor_pair_frame_is_pure (R K v i (t-2*k)) (R K v i (2*k)) U b₀ d₀
  have hSum := hS r.A r.radius hr r.radius_ideal
  have hSumFrame : gS.hom.app U (ambientCompatibleFrameSection
      (siteTensor (R K v i (t-2*k)) (R K v i (2*k))) U
        (actualNativeOpenTensorPairFrame (R K v i (t-2*k)) (R K v i (2*k)) U b₀ d₀)) =
    ambientCompatibleFrameSection (R K v i t) U w₀ :=
    (congrArg (gS.hom.app U).hom hPair).trans hSum
  exact actual_native_nested_tensor_trivial_left_scalar eB gN gS U a b₀ c₀ d₀ w₀ s (n^k)
    hB hNₖ hSumFrame
end EPIPaperISexticProj.E0AlgebraicSpecialization
