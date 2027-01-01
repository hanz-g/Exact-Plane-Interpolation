import EPIPaperISexticOriginalCobleEiCubicTensorFrameFromResidual

/-! Extend the exact same old cubic/normal comparison to ANY
actual smaller old open contained in the common cubic neighbourhood,
without rescaling a chosen source or target frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativeRestrictedCommonFrame EPI.ActualOpenModuleFrame EPI.ActualSiteTensorSection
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
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev J := (originalCobleOldExceptionalIdeal K)^2
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_cubic_tensor_frame_on_smaller_old_open
    (i : Fin 10) (c : planeGrade K 3) (U : (Y K).Opens)
    (a : Z K i ⟶ U.toScheme) (ha : a ≫ U.ι = j K i)
    (e : (O (Y K)).restrict U.ι ≅ (D K i).sheaf.restrict U.ι)
    (he : e.hom ≫ (restrictFunctor U.ι).map ((D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K c) =
      (restrictFunctor U.ι).map (originalCobleOldSexticPulledArrow K))
    (F : OriginalCobleEiCubicTensorProductData K i) (V : (Y K).Opens) (hUV : V≤U)
    (hV : V ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K 0)
    (eJ : O V.toScheme ≅ (J K).sheaf.restrict V.ι)
    (eG : O V.toScheme ≅ (G K).sheaf.restrict V.ι)
    (α u g : Γ(Y K,V))
    (hα : IsUnit α) (hC : IsUnit (originalCobleOldPulledCubicCoefficient K c 0 V hV))
    (hJ : actualNativeIncludedIdealValue (J K) V
      (ambientCompatibleFrameSection (J K).sheaf V eJ) = u^2)
    (hG : actualNativeIncludedIdealValue (G K) V
      (ambientCompatibleFrameSection (G K).sheaf V eG) = g)
    (hRes : α * originalCobleOldPulledSexticCoefficient K 0 V hV = u^2*g) :
    let W : (E K i).Opens := (p K i) ⁻¹ᵁ V
    let eZ : O (Z K i) ≅ (Scheme.Modules.pullback (j K i)).obj (D K i).sheaf :=
      originalCobleOldCubicFrameOnUnionFromAmbient K i U a ha e
    let T : (E K i).Modules := siteTensor ((Scheme.Modules.pullback (p K i)).obj (J K).sheaf)
      ((Scheme.Modules.pullback (p K i)).obj (G K).sheaf)
    let frame : O W.toScheme ≅ T.restrict W.ι :=
      actualNativePullbackTensorTargetFrame (p K i) (J K).sheaf (G K).sheaf V eJ eG
    ∃ w : (Γ(Y K,V))ˣ,
      (↑w : Γ(Y K,V)) = α * (originalCobleOldPulledCubicCoefficient K c 0 V hV)^2 ∧
      (let r : Γ(E K i,W) := (p K i).app V (↑w⁻¹ : Γ(Y K,V))
       (originalCobleEiActualCubicTensorFrame K i eZ F).hom.app W (1 : Γ(E K i,W)) =
         r • ambientCompatibleFrameSection T W frame) := by
  have hImage : ∃ A : U.toScheme.Opens, U.ι ''ᵁ A=V :=
    ⟨(TopologicalSpace.Opens.map U.ι.base).obj V,(U.ι.image_preimage_eq_opensRange_inf V).trans
      (inf_eq_right.mpr (hUV.trans U.opensRange_ι.ge))⟩
  obtain ⟨A,hA⟩ := hImage
  subst V
  exact original_coble_actual_Ei_cubic_tensor_frame_from_residual K i c U a ha e he F A hV eJ eG
    α u g hα hC hJ hG hRes

end EPIPaperISexticProj.E0AlgebraicSpecialization
