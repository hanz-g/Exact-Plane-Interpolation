import EPIPaperISexticOriginalCobleDVRSecondWFromOldGamma
import EPIActualIdealTimesModuleFrameTransition

/-! Transport a genuine horizontal Gamma frame to the actual W source
or untwisted target. The chosen old comparisons are the ones respecting
the original included ideal and included product. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualIdealTimesModuleFrameTransition EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry
universe u

namespace EPI.ActualHorizontalPullbackFrame
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def comparedPullbackFrame {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (M : Y.Modules) (N : X.Modules) (E : N ≅ (pullback f).obj M)
    (e : O U.toScheme ≅ M.restrict U.ι) :
    O (f ⁻¹ᵁ U).toScheme ≅ N.restrict (f ⁻¹ᵁ U).ι :=
  EPI.ActualPullbackOpenFrame.pullbackOpenFrame f U M e ≪≫
    (restrictFunctor (f ⁻¹ᵁ U).ι).mapIso E.symm

theorem comparedPullbackFrame_transition {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (M : Y.Modules) (N : X.Modules) (E : N ≅ (pullback f).obj M)
    (e₀ e₁ : O U.toScheme ≅ M.restrict U.ι) (r : Γ(U.toScheme,⊤))
    (h : e₁.hom = (O U.toScheme).globalSectionsSmul r ≫ e₀.hom) :
    (comparedPullbackFrame f U M N E e₁).hom =
      (O (f ⁻¹ᵁ U).toScheme).globalSectionsSmul ((morphismRestrict f U).appTop r) ≫
        (comparedPullbackFrame f U M N E e₀).hom := by
  let j := (restrictFunctor (f ⁻¹ᵁ U).ι).map E.inv
  let z := (O (f ⁻¹ᵁ U).toScheme).globalSectionsSmul ((morphismRestrict f U).appTop r)
  let a := (EPI.ActualPullbackOpenFrame.pullbackOpenFrame f U M e₀).hom
  exact (congrArg (fun g => g ≫ j) (actual_pulled_frame_transition f U M e₀ e₁ r h)).trans
    (Category.assoc z a j)

end EPI.ActualHorizontalPullbackFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.ActualHorizontalPullbackFrame
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev a := (originalCobleStrictTransformIdeal K).subschemeι
private abbrev G := originalCobleDVRSecondGlobalWToGamma K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A₀ (t : ℕ) := (pullback (a K)).obj ((J₀ K)^t).sheaf
private abbrev B₀ (d q : ℕ) :=
  (pullback (a K)).obj (product ((J₀ K)^(2*q)) (originalCobleOldActualPulledTwist K d))
private abbrev AW (t : ℕ) := (pullback (w K v)).obj ((pullback (i K v)).obj
  (originalCobleDVRSecondExtendingSource K v t))
private abbrev BW₀ (d q : ℕ) := (pullback (w K v)).obj ((pullback (i K v)).obj
  (originalCobleDVRSecondExtendingAmbient K v d q))

def originalCobleDVRSecondWSourceIso_from_Gamma (t : ℕ) :
    AW K v t ≅ (pullback (G K v)).obj (A₀ K t) :=
  let E := Classical.choose (originalCobleDVRFirst_actual_old_J_power_module_comparison K v t)
  originalCobleDVRSecond_W_pullback_from_old_Gamma K v ((J K v)^t).sheaf ≪≫
    (pullback (G K v)).mapIso ((pullback (a K)).mapIso E)

def originalCobleDVRSecondWAmbientIso_from_Gamma (d q : ℕ) :
    BW₀ K v d q ≅ (pullback (G K v)).obj (B₀ K d q) :=
  let E := Classical.choose (originalCobleDVRFirstMarkedPlaneTwist_old_actual_product_iso K v d (2*q))
  originalCobleDVRSecond_W_pullback_from_old_Gamma K v
    (originalCobleDVRFirstMarkedPlaneTwist K v d (2*q)) ≪≫
      (pullback (G K v)).mapIso ((pullback (a K)).mapIso E)

abbrev originalCobleDVRSecondWSourceFrame_from_Gamma (t : ℕ) (U : (OriginalCobleActualStrictTransform K).Opens)
    (e : O U.toScheme ≅ (A₀ K t).restrict U.ι) :
    O ((G K v) ⁻¹ᵁ U).toScheme ≅ (AW K v t).restrict ((G K v) ⁻¹ᵁ U).ι :=
  comparedPullbackFrame (G K v) U (A₀ K t) (AW K v t) (originalCobleDVRSecondWSourceIso_from_Gamma K v t) e

abbrev originalCobleDVRSecondWAmbientFrame_from_Gamma (d q : ℕ)
    (U : (OriginalCobleActualStrictTransform K).Opens)
    (e : O U.toScheme ≅ (B₀ K d q).restrict U.ι) :
    O ((G K v) ⁻¹ᵁ U).toScheme ≅ (BW₀ K v d q).restrict ((G K v) ⁻¹ᵁ U).ι :=
  comparedPullbackFrame (G K v) U (B₀ K d q) (BW₀ K v d q)
    (originalCobleDVRSecondWAmbientIso_from_Gamma K v d q) e

theorem originalCobleDVRSecondWSourceFrame_from_Gamma_transition (t : ℕ)
    (U : (OriginalCobleActualStrictTransform K).Opens)
    (e₀ e₁ : O U.toScheme ≅ (A₀ K t).restrict U.ι) (r : Γ(U.toScheme,⊤))
    (h : e₁.hom = (O U.toScheme).globalSectionsSmul r ≫ e₀.hom) :
    (originalCobleDVRSecondWSourceFrame_from_Gamma K v t U e₁).hom =
      (O ((G K v) ⁻¹ᵁ U).toScheme).globalSectionsSmul ((morphismRestrict (G K v) U).appTop r) ≫
        (originalCobleDVRSecondWSourceFrame_from_Gamma K v t U e₀).hom :=
  comparedPullbackFrame_transition (G K v) U _ _ (originalCobleDVRSecondWSourceIso_from_Gamma K v t) e₀ e₁ r h

end EPIPaperISexticProj.E0AlgebraicSpecialization
