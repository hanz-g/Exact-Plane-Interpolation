import EPIPaperISexticOriginalCobleEiCubicTensorFrameScaledValue

/-! Normalize the original common F/C² frame coefficient with the
literal corrected old residual αF=u²g and the SAME original cubic
on the actual old affine. No arbitrary rescaling remains: the
scalar is the inverse of αC² in the old coefficient ring. -/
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

theorem original_coble_actual_Ei_cubic_tensor_frame_from_residual
    (i : Fin 10) (c : planeGrade K 3) (U : (Y K).Opens)
    (a : Z K i ⟶ U.toScheme) (ha : a ≫ U.ι = j K i)
    (e : (O (Y K)).restrict U.ι ≅ (D K i).sheaf.restrict U.ι)
    (he : e.hom ≫ (restrictFunctor U.ι).map ((D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K c) =
      (restrictFunctor U.ι).map (originalCobleOldSexticPulledArrow K))
    (F : OriginalCobleEiCubicTensorProductData K i) (A : U.toScheme.Opens)
    (hV : U.ι ''ᵁ A ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K 0)
    (eJ : O (U.ι ''ᵁ A).toScheme ≅ (J K).sheaf.restrict (U.ι ''ᵁ A).ι)
    (eG : O (U.ι ''ᵁ A).toScheme ≅ (G K).sheaf.restrict (U.ι ''ᵁ A).ι)
    (α u g : Γ(Y K,U.ι ''ᵁ A))
    (hα : IsUnit α) (hC : IsUnit (originalCobleOldPulledCubicCoefficient K c 0 (U.ι ''ᵁ A) hV))
    (hJ : actualNativeIncludedIdealValue (J K) (U.ι ''ᵁ A)
      (ambientCompatibleFrameSection (J K).sheaf (U.ι ''ᵁ A) eJ) = u^2)
    (hG : actualNativeIncludedIdealValue (G K) (U.ι ''ᵁ A)
      (ambientCompatibleFrameSection (G K).sheaf (U.ι ''ᵁ A) eG) = g)
    (hRes : α * originalCobleOldPulledSexticCoefficient K 0 (U.ι ''ᵁ A) hV = u^2*g) :
    let V : (Y K).Opens := U.ι ''ᵁ A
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
  let V := U.ι ''ᵁ A
  let C := originalCobleOldPulledCubicCoefficient K c 0 V hV
  let T := originalCobleOldPulledSexticCoefficient K 0 V hV
  let s := actualNativeRestrictedCommonFrameSection U e A
  obtain ⟨α',hα'⟩ := hα
  obtain ⟨C',hC'⟩ := hC
  let w := α' * C'^2
  have hw : (↑w : Γ(Y K,V)) = α * C^2 := by
    change (↑α' : Γ(Y K,V)) * (↑C' : Γ(Y K,V))^2 = α*C^2
    rw [hα',hC']
  have hFC : C^2 * actualNativeIncludedIdealValue (D K i) V s = T :=
    original_coble_actual_cubic_common_frame_included_coefficient K i c U e he A 0 hV
  have h := calc
    (↑w : Γ(Y K,V)) * actualNativeIncludedIdealValue (D K i) V s =
        (α*C^2) * actualNativeIncludedIdealValue (D K i) V s := congrArg (· * _) hw
    _ = α * (C^2 * actualNativeIncludedIdealValue (D K i) V s) := mul_assoc _ _ _
    _ = α * T := congrArg (α * ·) hFC
    _ = u^2*g := hRes
    _ = actualNativeIncludedIdealValue (J K) V (ambientCompatibleFrameSection (J K).sheaf V eJ) *
        actualNativeIncludedIdealValue (G K) V (ambientCompatibleFrameSection (G K).sheaf V eG) := by rw [hJ,hG]
  exact ⟨w,hw,original_coble_actual_Ei_cubic_tensor_frame_scaled_value K i U a ha e F A eJ eG w h⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
