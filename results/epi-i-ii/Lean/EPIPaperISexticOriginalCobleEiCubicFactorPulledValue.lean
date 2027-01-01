import EPIActualNativeIteratedGlobalPullbackFrameValue
import EPIActualNativeRestrictedCommonFrameSectionRestriction
import EPIPaperISexticOriginalCobleOldEiCubicFactorPullbackFromUnion

/-! The SAME original F/C² trivialization on the actual schematic
Γ∪E_i has, after pulling to E_i, the adjunction of its actual
native ambient frame section on any smaller old chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativePulledFrameUnit EPI.ActualNativePullbackSections
open EPI.ActualNativeRestrictedCommonFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev b (i : Fin 10) := originalCobleOldExceptionalToGammaUnion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_cubic_factor_pulled_value
    (i : Fin 10) (U : (Y K).Opens) (a : Z K i ⟶ U.toScheme) (ha : a ≫ U.ι = j K i)
    (e : (O (Y K)).restrict U.ι ≅ (D K i).sheaf.restrict U.ι)
    (A : U.toScheme.Opens) (W : (E K i).Opens)
    (hW : W ≤ (p K i) ⁻¹ᵁ (U.ι ''ᵁ A)) :
    let eZ := originalCobleOldCubicFrameOnUnionFromAmbient K i U a ha e
    (originalCobleOldEiCubicFactorPullbackFrame K i eZ).hom.app W (1 : Γ(E K i,W)) =
      actualNativePullSectionLE (p K i) (D K i).sheaf (U.ι ''ᵁ A) W hW
        (actualNativeRestrictedCommonFrameSection U e A) := by
  let M := (D K i).sheaf
  let f := j K i
  let g := b K i
  let q := p K i
  let hq := (original_coble_old_Gamma_and_labelled_Ei_inclusions_over_Y K i).2
  let e0 := actualNativeRestrictedCommonOpenFrame U e
  let eZ := originalCobleOldCubicFrameOnUnionFromAmbient K i U a ha e
  let s := ambientCompatibleFrameSection M U e0
  have hf : (⊤ : (Z K i).Opens) ≤ f ⁻¹ᵁ U := by
    rw [show f = a ≫ U.ι from ha.symm]
    change ⊤ ≤ a ⁻¹ᵁ (U.ι ⁻¹ᵁ U)
    rw [U.ι_preimage_self]
    exact le_rfl
  have heZ : eZ.hom.app ⊤ (1 : Γ(Z K i,⊤)) =
      actualNativePullSectionLE f M U ⊤ hf s :=
    actual_native_factor_open_global_frame_value f U a ha M e0 hf
  have hW' : W ≤ q ⁻¹ᵁ U := hW.trans (q.preimage_mono (U.ι_image_le A))
  have hLocal := actual_native_iterated_global_pullback_frame_from_open_value f g q hq M eZ U s hf heZ W hW'
  change (actualNativeIteratedGlobalPullbackFrame f g q hq M eZ).hom.app W (1 : Γ(E K i,W)) = _
  exact hLocal.trans ((actualNativePullSectionLE_restrict_target q M (U.ι_image_le A) W hW s).symm.trans
    (congrArg (actualNativePullSectionLE q M (U.ι ''ᵁ A) W hW)
      (actual_native_restricted_common_frame_section_is_restriction U e A).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
