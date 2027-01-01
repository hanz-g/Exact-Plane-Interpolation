import EPIPaperISexticOriginalCobleDVRSecondEiCalibratedTargetScalarScopeProof

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open EPI.ActualNativePulledFrameUnit EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeDoubleProductImage
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
open Stage9Native
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
theorem original_coble_actual_Ei_calibrated_extending_target_scalar_value
    (i : Fin 10) (d : ℕ) (A : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d))
    (e : B₀ K (q d) ((n d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (n d : ℤ))
    (he : e.hom≫originalCobleOldNativePulledSexticPower K (q d) (n d)=
      doubleProductι ((J K)^(2*q d)) ((D K)^(q d)) (M K ((n d : ℤ)+((6*q d : ℕ):ℤ))))
    (a : E K i ⟶ (U_P K).toScheme) (ha : a≫(U_P K).ι=l K i)
    (r : C K i) (hT : r.A.val≤T K) (hR : r.A.val≤p K ⁻¹ᵁ (U K).val)
    (b : O r.A.val.toScheme ≅ (B K d).restrict r.A.val.ι)
    (hb : b=nativeDirectSubopenFrame hT (B K d) (originalCobleActualGammaARawTotalTargetFrame K d)) :
    let W : (E K i).Opens := f K i ⁻¹ᵁ r.A.val
    let cR : Γ(E K i,W) :=
      r.residue (Ideal.Quotient.mk (EPIPaperI.CobleWeightedActualCoefficientClasses.pairIdeal r.radius r.oldEquation)
        ((p K).appLE (U K).val r.A.val hR (α K)))
    (originalCobleActualEiCalibratedExtendingTargetIso K i d A e a ha).hom.app W
      (ambientCompatibleFrameSection ((Scheme.Modules.pullback (f K i)).obj (B K d)) W (pullbackOpenFrame (f K i) r.A.val (B K d) b)) =
      (originalCobleActualEiStructuralScalar K i W d : Γ(E K i,W)) * cR^(q d) := by
  let I : Input K i d := ⟨A,e,he,a,ha,r,hT,hR,b,hb⟩
  exact actual_stage9_target_scope_value K i d I

end EPIPaperISexticProj.E0AlgebraicSpecialization
