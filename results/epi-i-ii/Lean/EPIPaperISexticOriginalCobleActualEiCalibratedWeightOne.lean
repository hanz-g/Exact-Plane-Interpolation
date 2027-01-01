import EPIPaperISexticOriginalCobleEiRadiusPowerActualIso
import EPIActualNativeRegularGeneratorSamePulledSection
import EPIActualNativeAmbientHomFrameValue

/-! Transport the one actual old normal square iso to the original
total ideal modules on the SAME closed E_i. The coefficient of the
chosen τ-old frame becomes exactly the coefficient of its literal
oldEquation generator against the genuine squared radius frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualIdealRegularFrame EPI.ActualNativePulledFrameUnit
open EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev L : (S K).Modules := (Scheme.Modules.pullback (j K v)).obj (V K v).sheaf
private abbrev N (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj (L K v)
private abbrev H (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj ((J₀ K)^2).sheaf
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleActualEiCalibratedWeightOneIso (i : Fin 10)
    (e : N K v i ≅ H K i)
    (eR : (Scheme.Modules.pullback (j K v)).obj ((J K v)^2).sheaf ≅ ((J₀ K)^2).sheaf) :
    (Scheme.Modules.pullback (f K v i)).obj (V K v).sheaf ≅ (Scheme.Modules.pullback (f K v i)).obj ((J K v)^2).sheaf :=
  ((pullbackComp (p K i) (j K v)).app (V K v).sheaf).symm ≪≫ e ≪≫
    (originalCobleEiRadiusPowerActualIso K v i 2 eR).symm

theorem original_coble_actual_Ei_calibrated_weight_one_frame_value
    (i : Fin 10) (e : N K v i ≅ H K i)
    (eR : (Scheme.Modules.pullback (j K v)).obj ((J K v)^2).sheaf ≅ ((J₀ K)^2).sheaf)
    (heR : eR.hom≫((J₀ K)^2).sheafι=nativePulledIncludedIdeal (j K v) ((J K v)^2))
    (r : C K v i)
    (hAff : IsAffineOpen ((j K v)⁻¹ᵁ r.A.val))
    (hReg : IsRegular ((j K v).app r.A.val r.radius))
    (hOld : (J₀ K).ideal (⟨(j K v)⁻¹ᵁ r.A.val,hAff⟩ : (S K).affineOpens)=
      Ideal.span {((j K v).app r.A.val r.radius)})
    (a : O r.A.val.toScheme ≅ (V K v).sheaf.restrict r.A.val.ι)
    (ha : (V K v).sheafι.app r.A.val (ambientCompatibleFrameSection (V K v).sheaf r.A.val a)=r.oldEquation)
    (s : Γ(E K i,(f K v i)⁻¹ᵁ r.A.val))
    (hs : let U : (S K).affineOpens := ⟨(j K v)⁻¹ᵁ r.A.val,hAff⟩
      let W := (f K v i)⁻¹ᵁ r.A.val
      ambientNativeHomFrameCoefficient e.hom W
        (pullbackOpenFrame (p K i) U.val (L K v) (pullbackOpenFrame (j K v) r.A.val (V K v).sheaf a))
        (pullbackOpenFrame (p K i) U.val ((J₀ K)^2).sheaf
          (actualNativeIdealPowerGeneratorFrame (J₀ K) U ((j K v).app r.A.val r.radius) hReg hOld 2))=s) :
    let W := (f K v i)⁻¹ᵁ r.A.val
    (originalCobleActualEiCalibratedWeightOneIso K v i e eR).hom.app W
      (ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K v i)).obj (V K v).sheaf) W
        (pullbackOpenFrame (f K v i) r.A.val (V K v).sheaf
          (generatorOpenIso (V K v) r.A r.oldEquation r.old_regular.left r.old_ideal r.A.val le_rfl))) =
      s • ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K v i)).obj ((J K v)^2).sheaf) W
        (pullbackOpenFrame (f K v i) r.A.val ((J K v)^2).sheaf
          (originalCobleActualEiRadiusPowerFrame K v i r 2)) := by
  let U : (S K).affineOpens := ⟨(j K v)⁻¹ᵁ r.A.val,hAff⟩
  let W := (f K v i)⁻¹ᵁ r.A.val
  let A := (Scheme.Modules.pullback (f K v i)).obj (V K v).sheaf
  let B := (Scheme.Modules.pullback (f K v i)).obj ((J K v)^2).sheaf
  let a₀ := ambientCompatibleFrameSection A W (pullbackOpenFrame (f K v i) r.A.val (V K v).sheaf a)
  let a₁ := ambientCompatibleFrameSection A W
    (pullbackOpenFrame (f K v i) r.A.val (V K v).sheaf
      (generatorOpenIso (V K v) r.A r.oldEquation r.old_regular.left r.old_ideal r.A.val le_rfl))
  let an := pullbackOpenFrame (p K i) U.val (L K v) (pullbackOpenFrame (j K v) r.A.val (V K v).sheaf a)
  let bn := pullbackOpenFrame (p K i) U.val ((J₀ K)^2).sheaf
    (actualNativeIdealPowerGeneratorFrame (J₀ K) U ((j K v).app r.A.val r.radius) hReg hOld 2)
  let b₀ := ambientCompatibleFrameSection B W
    (pullbackOpenFrame (f K v i) r.A.val ((J K v)^2).sheaf
      (originalCobleActualEiRadiusPowerFrame K v i r 2))
  let b₁ := ambientCompatibleFrameSection (H K i) W bn
  let c := ((pullbackComp (p K i) (j K v)).app (V K v).sheaf).symm
  let d := originalCobleEiRadiusPowerActualIso K v i 2 eR
  have hA : a₀=a₁ :=
    actual_native_regular_generator_frame_same_pulled_section (f K v i) (V K v)
      r.A r.oldEquation r.old_regular r.old_ideal a ha
  have hComp : c.hom.app W a₀=ambientCompatibleFrameSection (N K v i) W an :=
    actual_native_pullback_open_frame_iterated_value (j K v) (p K i) (V K v).sheaf r.A.val a
  have hE : e.hom.app W (ambientCompatibleFrameSection (N K v i) W an)=s • b₁ :=
    (actual_native_ambient_Hom_frame_value e.hom W an bn).trans (congrArg (· • b₁) hs)
  have hR : d.hom.app W b₀=b₁ :=
    original_coble_Ei_radius_power_actual_iso_reads_true_radius K v i 2 eR heR r hAff hReg hOld
  have hR' : d.inv.app W b₁=b₀ :=
    (congrArg (d.inv.app W).hom hR.symm).trans
      (congrArg (fun m : B ⟶ B => m.app W b₀) d.hom_inv_id)
  change d.inv.app W (e.hom.app W (c.hom.app W a₁))=s • b₀
  rw [←hA,hComp,hE]
  exact (d.inv.app_smul _ _).trans (congrArg (s • ·) hR')

end EPIPaperISexticProj.E0AlgebraicSpecialization
