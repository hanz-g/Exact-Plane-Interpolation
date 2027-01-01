import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamCanonicalGenerators
import EPIPaperISexticOriginalCobleDVRSecondActualWNormalAllFrames
import EPIActualIdealPowerNativeTransition
import EPIPaperICobleWeightedNativeRestrictionOverlap

/-! Actual comparison of the same included Γ seam generator on a
physical W chart and a canonical Euler cell. The unit ell is uniquely
determined by the literal equality in the actual common affine
structure ring, with the same equality in the native ideal module.
This is not a numerical line-degree or extending-Hom transition. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CobleWeightedActualCoefficientClasses Scheme.Modules
open EPI.ActualIdealPowerNativeTransition EPI.ActualNativeLaurentChartReadback
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev I := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev D := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev M := (D K).sheaf
private abbrev C (i k : Fin 2) := originalActualEulerSeamCellOpen K i k
private abbrev G (i k : Fin 2) := originalActualEulerSeamCanonicalGenerator K i k
private abbrev E (i k : Fin 2) := originalActualEulerSeamCanonicalIdealFrame K i k
private abbrev S (i k : Fin 2) := ambientCompatibleFrameSection (M K) (C K i k) (E K i k)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem read_restricted {U V : (W K).Opens} (h : V≤U)
    (e : O U.toScheme ≅ (M K).restrict U.ι) :
    (D K).sheafι.app V (ambientCompatibleFrameSection (M K) V (nativeDirectSubopenFrame h (M K) e)) =
      (W K).presheaf.map (homOfLE h).op
        ((D K).sheafι.app U (ambientCompatibleFrameSection (M K) U e)) :=
  (congrArg ((D K).sheafι.app V).hom (native_direct_subopen_frame_ambient_section (M K) h e)).trans
    ((D K).sheafι_app_map (homOfLE h) (ambientCompatibleFrameSection (M K) U e))

theorem original_actual_Euler_seam_physical_lambda_on_common_affine
    (i k : Fin 2) (U : (Y K).Opens)
    (a : O U.toScheme ≅ (I K).sheaf.restrict U.ι)
    (c : O ((j K)⁻¹ᵁ U).toScheme ≅ (M K).restrict ((j K)⁻¹ᵁ U).ι)
    (hc : (D K).sheafι.app ((j K)⁻¹ᵁ U)
      (ambientCompatibleFrameSection (M K) ((j K)⁻¹ᵁ U) c) =
        (j K).app U ((I K).sheafι.app U (ambientCompatibleFrameSection (I K).sheaf U a)))
    (T : (W K).affineOpens) (h₀ : T.val≤C K i k) (h₁ : T.val≤(j K)⁻¹ᵁ U) :
    let g₀ := (W K).presheaf.map (homOfLE h₀).op (G K i k)
    let g₁ := (W K).presheaf.map (homOfLE h₁).op
      ((j K).app U ((I K).sheafι.app U (ambientCompatibleFrameSection (I K).sheaf U a)))
    ∃ ell : Γ(W K,T.val), IsUnit ell ∧ g₁=ell*g₀ ∧
      (M K).presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection (M K) ((j K)⁻¹ᵁ U) c) =
        ell • (M K).presheaf.map (homOfLE h₀).op (S K i k) ∧
      ∀ μ : Γ(W K,T.val), g₁=μ*g₀ → μ=ell := by
  let e₀ := nativeDirectSubopenFrame h₀ (M K) (E K i k)
  let e₁ := nativeDirectSubopenFrame h₁ (M K) c
  let g₀ := (W K).presheaf.map (homOfLE h₀).op (G K i k)
  let g₁ := (W K).presheaf.map (homOfLE h₁).op
    ((j K).app U ((I K).sheafι.app U (ambientCompatibleFrameSection (I K).sheaf U a)))
  have hRead₀ : (D K).sheafι.app T.val (ambientCompatibleFrameSection (M K) T.val e₀)=g₀ :=
    (read_restricted K h₀ (E K i k)).trans
      (congrArg ((W K).presheaf.map (homOfLE h₀).op).hom
        (original_actual_Euler_seam_ideal_frame_inclusion K i k))
  have hRead₁ : (D K).sheafι.app T.val (ambientCompatibleFrameSection (M K) T.val e₁)=g₁ :=
    (read_restricted K h₁ c).trans
      (congrArg ((W K).presheaf.map (homOfLE h₁).op).hom hc)
  have hP₀ := actual_ideal_native_frame_gives_regular_principal (D K) T e₀
  have hP₁ := actual_ideal_native_frame_gives_regular_principal (D K) T e₁
  have hReg₀ : IsRegular g₀ := hRead₀ ▸ hP₀.1
  have hI₀ : (D K).ideal T=Ideal.span (Set.singleton g₀) :=
    hP₀.2.trans (congrArg (fun w : Γ(W K,T.val) => Ideal.span (Set.singleton w)) hRead₀)
  have hI₁ : (D K).ideal T=Ideal.span (Set.singleton g₁) :=
    hP₁.2.trans (congrArg (fun w : Γ(W K,T.val) => Ideal.span (Set.singleton w)) hRead₁)
  obtain ⟨ell,hell,hEq⟩ := regular_equal_principal_generators_unit_ratio g₀ g₁ hReg₀.left
    (hI₁.symm.trans hI₀)
  refine ⟨ell,hell,hEq,?_,?_⟩
  · apply (D K).sheafι_app_injective T.val
    have hr₁ : (D K).sheafι.app T.val
        ((M K).presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection (M K) ((j K)⁻¹ᵁ U) c))=g₁ :=
      (congrArg ((D K).sheafι.app T.val).hom (native_direct_subopen_frame_ambient_section (M K) h₁ c)).symm.trans hRead₁
    have hr₀ : (D K).sheafι.app T.val ((M K).presheaf.map (homOfLE h₀).op (S K i k))=g₀ :=
      (congrArg ((D K).sheafι.app T.val).hom
        (native_direct_subopen_frame_ambient_section (M K) h₀ (E K i k))).symm.trans hRead₀
    exact hr₁.trans (hEq.trans ((congrArg (ell * ·) hr₀).symm.trans
      (Scheme.Modules.Hom.app_smul (D K).sheafι ell _).symm))
  · intro μ hμ
    apply hReg₀.left
    exact (mul_comm g₀ μ).trans (hμ.symm.trans (hEq.trans (mul_comm ell g₀)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
