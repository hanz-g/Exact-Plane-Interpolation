import EPIPaperISexticOriginalCobleDVRSecondActualEiWeightedPairAtlas
import EPIActualClosedFlagWeightedCoefficient

/-! Choose actual cofinal affine weighted charts on the original
marked closed E_i → old → original second total family. Their
coefficient ring is the actual structure ring on the literal
preimage of each chart in that very E_i. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData
open EPI.ActualClosedFlagWeightedPair EPI.ActualClosedFlagWeightedCoefficient
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPIPaperI.CobleWeightedActualCoefficientClasses
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v

structure OriginalCobleActualEiWeightedChart (i : Fin 10) where
  A : (Y K v).affineOpens
  radius : Γ(Y K v,A.val)
  oldEquation : Γ(Y K v,A.val)
  radius_ideal : (J K v).ideal A = Ideal.span (Set.singleton radius)
  old_ideal : (originalCobleDVRSecondActualOldAmbientIdeal K v).ideal A = Ideal.span (Set.singleton oldEquation)
  old_regular : IsRegular oldEquation
  radius_mod_old_regular : IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton oldEquation)) radius)
  residue : (Γ(Y K v,A.val) ⧸ pairIdeal radius oldEquation) ≃+* Γ(E K i,p K i ⁻¹ᵁ (j K v ⁻¹ᵁ A.val))
  residue_on_coeff : ∀ a : Γ(Y K v,A.val),
    residue (Ideal.Quotient.mk (pairIdeal radius oldEquation) a) =
      (p K i).app (j K v ⁻¹ᵁ A.val) ((j K v).app A.val a)

theorem exists_original_coble_actual_Ei_weighted_chart
    (i : Fin 10) (T : (Y K v).Opens) (x : E K i) (hx : j K v (p K i x) ∈ T) :
    ∃ r : OriginalCobleActualEiWeightedChart K v i, r.A.val ≤ T ∧ j K v (p K i x) ∈ r.A.val := by
  let _ : IsClosedImmersion (originalCobleDVRSecondCentralOldInclusion K v) :=
    originalCobleDVRSecondCentralOldInclusion_isClosedImmersion K v
  let _ : IsClosedImmersion (originalCobleDVRSecondCentralToGlobal K v) :=
    MorphismProperty.of_isPullback (originalCobleDVRSecondCentralOverOld_cartesian K v).flip
      (originalCobleDVROldToFirst_isClosedImmersion K v)
  let _ : IsClosedImmersion (j K v) := IsClosedImmersion.comp _ _
  let _ : IsClosedImmersion (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)) := by
    change IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
      literalSexticOriginalQuotientToPlane K)
    let _ : IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i)) :=
      originalY0MarkedFieldPoint_isClosedImmersion K (originalCobleFinTenOrder i)
    let _ : IsClosedImmersion (literalSexticOriginalQuotientToPlane K) :=
      literalSexticOriginalQuotientToPlane_isClosedImmersion K
    infer_instance
  let _ : IsClosedImmersion (p K i) := inferInstanceAs (IsClosedImmersion (p K i))
  obtain ⟨A,hAT,hA,u,w,hu,hw,hr,hru,hOwn⟩ :=
    original_coble_actual_Ei_cofinal_ambient_weighted_regular_pair K v i T x hx
  let B := actual_closed_affine_preimage (j K v) A
  have hImage : (J K v).comap (j K v) = originalCobleOldExceptionalIdeal K :=
    original_coble_actual_second_pulled_first_exceptional_on_old K v
  have hOwn' : ((J K v).comap (j K v)).ideal B = (p K i).ker.ideal B :=
    (congrArg (fun I : (S K).IdealSheafData => I.ideal B) hImage).trans hOwn
  obtain ⟨e,he⟩ := actual_closed_flag_pair_residue_ring (j K v) (p K i) (J K v) A u w hu hw hOwn'
  exact ⟨⟨A,u,w,hu,hw,hr,hru,e,he⟩,hAT,hA⟩

theorem original_coble_actual_Ei_weighted_chart_residue_vectors
    (i : Fin 10) (r : OriginalCobleActualEiWeightedChart K v i)
    (l : ℕ) (f : Γ(Y K v,r.A.val)) (hf : f ∈ weightIdeal r.radius r.oldEquation l) :
    ∃! c : Fin (l/2+1) → Γ(E K i,p K i ⁻¹ᵁ (j K v ⁻¹ᵁ r.A.val)),
      ∃ b : ℕ → Γ(Y K v,r.A.val),
        f - homogeneousWeightLift r.radius r.oldEquation l b ∈ weightIdeal r.radius r.oldEquation (l+1) ∧
        c = fun m => r.residue (Ideal.Quotient.mk (pairIdeal r.radius r.oldEquation) (b m.val)) := by
  obtain ⟨c,hc,huniq⟩ := actual_weighted_native_coefficients_exist_unique
    r.radius r.oldEquation r.old_regular.left r.radius_mod_old_regular l f hf
  refine ⟨fun m => r.residue (c m),?_,?_⟩
  · obtain ⟨b,hb,rfl⟩ := hc
    exact ⟨b,hb,rfl⟩
  · rintro z ⟨b,hb,rfl⟩
    funext m
    exact congrArg (fun d => r.residue (d m)) (huniq _ ⟨b,hb,rfl⟩)

theorem original_coble_actual_Ei_weighted_chart_next_weight_iff
    (i : Fin 10) (r : OriginalCobleActualEiWeightedChart K v i)
    (l : ℕ) (f : Γ(Y K v,r.A.val)) (b : ℕ → Γ(Y K v,r.A.val))
    (hb : f - homogeneousWeightLift r.radius r.oldEquation l b ∈
      weightIdeal r.radius r.oldEquation (l+1)) :
    f ∈ weightIdeal r.radius r.oldEquation (l+1) ↔
      ∀ m : Fin (l/2+1), r.residue (Ideal.Quotient.mk (pairIdeal r.radius r.oldEquation) (b m.val)) = 0 := by
  refine (mem_next_weight_iff_residue_vector_zero r.radius r.oldEquation
    r.old_regular.left r.radius_mod_old_regular l f b hb).trans ?_
  constructor
  · intro h m
    rw [h m,map_zero]
  · intro h m
    apply r.residue.injective
    exact (h m).trans (map_zero r.residue).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
