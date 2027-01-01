import EPIPaperISexticOriginalCobleActualEiCalibratedWeightOne
import EPIActualNativePulledIdealPowerIsoScalarAllFrames
import EPIActualNativePulledEqualIdealAllFrames

/-! For each weight k there is one global comparison of the actual
old-normal kth power with the actual radius 2kth power on E_i.
It raises the calibrated weight-one scalar to k on every original
weighted cofinal chart, with the original generator frames. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativeRegularIdealTensorPower
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev W (i : Fin 10) (r : C K v i) := f K v i ⁻¹ᵁ r.A.val
private abbrev N (i : Fin 10) (k : ℕ) : (E K i).Modules := (Scheme.Modules.pullback (f K v i)).obj ((V K v)^k).sheaf
private abbrev R (i : Fin 10) (k : ℕ) : (E K i).Modules := (Scheme.Modules.pullback (f K v i)).obj ((J K v)^k).sheaf

theorem original_coble_actual_Ei_calibrated_normal_power_frames
    (i : Fin 10) (e : (Scheme.Modules.pullback (f K v i)).obj (V K v).sheaf ≅ R K v i 2) (k : ℕ) :
    ∃ g : N K v i k ≅ R K v i (2*k),
      ∀ (r : C K v i) (s : Γ(E K i,W K v i r)),
        e.hom.app (W K v i r)
          (ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K v i)).obj (V K v).sheaf) (W K v i r)
            (pullbackOpenFrame (f K v i) r.A.val (V K v).sheaf
              (generatorOpenIso (V K v) r.A r.oldEquation r.old_regular.left r.old_ideal r.A.val le_rfl))) =
        s • ambientCompatibleFrameSection (R K v i 2) (W K v i r)
          (pullbackOpenFrame (f K v i) r.A.val ((J K v)^2).sheaf
            (originalCobleActualEiRadiusPowerFrame K v i r 2)) →
        g.hom.app (W K v i r)
          (ambientCompatibleFrameSection (N K v i k) (W K v i r)
            (pullbackOpenFrame (f K v i) r.A.val ((V K v)^k).sheaf
              (originalCobleActualEiOldPowerFrame K v i r k))) =
          s^k • ambientCompatibleFrameSection (R K v i (2*k)) (W K v i r)
            (pullbackOpenFrame (f K v i) r.A.val ((J K v)^(2*k)).sheaf
              (originalCobleActualEiRadiusPowerFrame K v i r (2*k))) := by
  have hV := original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v
  have hJ := original_coble_actual_second_pulled_first_exceptional_regular_principal K v
  obtain ⟨g,hg⟩ := actual_native_pulled_ideal_power_iso_scalar_on_all_frames
    (f K v i) (V K v) ((J K v)^2) hV (regular_principal_atlas_pow (J K v) hJ 2) e k
  obtain ⟨p,hp⟩ := actual_pulled_equal_ideal_all_frames (f K v i)
    (((J K v)^2)^k) ((J K v)^(2*k)) (pow_mul (J K v) 2 k).symm
  refine ⟨g ≪≫ p,?_⟩
  intro r s hs
  have hr := (original_coble_actual_Ei_chart_radius_generates_regularly_on_old K v i r).1
  have h₂ : ((J K v)^2).ideal r.A=Ideal.span {r.radius^2} :=
    (congrArg (fun I : Ideal Γ(Y K v,r.A.val) => I^2) r.radius_ideal).trans
      (Ideal.span_singleton_pow r.radius 2)
  have h := hg r.A r.oldEquation (r.radius^2) r.old_regular (hr.pow 2) r.old_ideal h₂ s hs
  let b₀ := actualNativeIdealPowerGeneratorFrame ((J K v)^2) r.A (r.radius^2) (hr.pow 2) h₂ k
  let c₀ := actualNativeIdealPowerGeneratorFrame (J K v) r.A r.radius hr r.radius_ideal (2*k)
  have hb₀ : ((((J K v)^2)^k).sheafι).app r.A.val
      (ambientCompatibleFrameSection (((J K v)^2)^k).sheaf r.A.val b₀) = (r.radius^2)^k :=
    actual_native_ideal_power_generator_frame_included_value ((J K v)^2) r.A (r.radius^2) (hr.pow 2) h₂ k
  have hc₀ : (((J K v)^(2*k)).sheafι).app r.A.val
      (ambientCompatibleFrameSection ((J K v)^(2*k)).sheaf r.A.val c₀) = r.radius^(2*k) :=
    actual_native_ideal_power_generator_frame_included_value (J K v) r.A r.radius hr r.radius_ideal (2*k)
  have hP := hp r.A.val b₀ c₀ (hb₀.trans ((pow_mul r.radius 2 k).symm.trans hc₀.symm))
  let a := actualNativePulledIdealPowerGeneratorSection (f K v i) (V K v) r.A
    r.oldEquation r.old_regular r.old_ideal k
  let b := actualNativePulledIdealPowerGeneratorSection (f K v i) ((J K v)^2) r.A
    (r.radius^2) (hr.pow 2) h₂ k
  let c := actualNativePulledIdealPowerGeneratorSection (f K v i) (J K v) r.A
    r.radius hr r.radius_ideal (2*k)
  change p.hom.app (W K v i r) (g.hom.app (W K v i r) a)=s^k • c
  exact (congrArg (p.hom.app (W K v i r)).hom h).trans
    ((p.hom.app_smul (s^k) b).trans
      (congrArg (fun x => s^k • x) hP))

end EPIPaperISexticProj.E0AlgebraicSpecialization
