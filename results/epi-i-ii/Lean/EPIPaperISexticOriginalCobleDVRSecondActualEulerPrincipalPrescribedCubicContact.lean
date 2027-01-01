import EPIPaperISexticOriginalCobleDVRSecondActualEulerPrescribedContact
import EPIPaperISexticOriginalCobleActualEiPrescribedCubicNeighbourhood
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativePrincipalRange
import EPIActualNativeRestrictedPulledFrameNested

/-! The same physical ordered contact, same ambient pair and raw
principal-arm frames can be retained while shrinking into any actual
old neighbourhood of that original contact (in particular the common
cubic frame and its cubic unit open). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualAffinePolynomialCommonRefinement EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeRegularProductPullback
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev i (b : Bool) (k : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder k)
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev D (b : Bool) (k : Fin 10) := originalCobleActualEulerBranchDenominator K (i b k)
private abbrev z : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K (v K) d t
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)≫originalCobleDVRSecondCentralToGlobal K (v K)

private abbrev S := OriginalCobleGluedOldArm K
private abbrev p (k : Fin 10) := CategoryTheory.Limits.pullback.fst
  (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder k))
private abbrev j₀ := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private theorem principal_eq_corrected_g_open : T₁ K=(T K).val :=
  originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s

theorem exists_original_coble_actual_Euler_principal_prescribed_contact_in_old_neighbourhood
    (d t : ℕ) (P₀ : P K d t)
    (hP : P₀.affine.inv≫P₀.U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K)
    (b : Bool) (k : Fin 10) (U' : (S K).Opens)
    (hU' : p K k (originalCobleGammaAOrderedContactToExceptional K (i b k) (z K)) ∈ U')
    (u₀ w₀ : Γ(S₂ K,(T K).val))
    (hJ : (J K).ideal (T K)=Ideal.span {u₀}) (hV : (V K).ideal (T K)=Ideal.span {w₀})
    (a₀ : O (T₁ K).toScheme ≅ (AS K t).restrict (T₁ K).ι)
    (b₀ : O (T₁ K).toScheme ≅ (BS K d).restrict (T₁ K).ι) :
    ∃ r : originalCobleActualEulerPrescribedContactRefinement K d t P₀ b k,
      (j₀ K)⁻¹ᵁ r.r.chart.A.val≤U' ∧
      r.r.chart.radius = (S₂ K).presheaf.map (homOfLE r.leT).op u₀ ∧
      r.r.chart.oldEquation = (S₂ K).presheaf.map (homOfLE r.leT).op w₀ ∧
      r.r.sourceFrame = nativeDirectSubopenFrame (r.leT.trans (principal_eq_corrected_g_open K).ge) (AS K t) a₀ ∧
      r.r.targetFrame = nativeDirectSubopenFrame (r.leT.trans (principal_eq_corrected_g_open K).ge) (BS K d) b₀ := by
  let y := originalCobleGammaAOrderedContactToExceptional K (i b k) (z K)
  let c : Spec (CommRingCat.of (WChartRing K)) ⟶ S₂ K :=
    originalCobleDVRSecondActualEulerPolynomialCell K 1 0≫w K
  have hFull : originalCobleActualWPolynomialFullToSecond K (v K) d t P₀ = c :=
    original_coble_actual_Euler_framed_finite_chart_full_arrow K d t P₀ hP
  have hPt : Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k))))≫c =
      originalCobleGammaAOrderedContactToExceptional K (i b k)≫originalCobleActualEiToSecond K (v K) k :=
    originalCobleDVRActualEulerBranchPolynomialPoint_over_old_contact K e b k he
  have hx : originalCobleActualWPolynomialFullToSecond K (v K) d t P₀
      (Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k)))) (z K)) =
        originalCobleActualEiToSecond K (v K) k y := by
    rw [hFull]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun f => f (z K)) hPt).trans (Scheme.Hom.comp_apply _ _ _))
  have hy : originalCobleActualEiToSecond K (v K) k y ∈ (T K).val :=
    originalCobleDVRActualEulerBranchAmbientContact_mem_corrected_open K (A₀ K) (Q K) e b k he (z K)
  have hD : branchPointEval K (a K (i b k)) (D K b k)≠0 :=
    originalCobleActualEulerBranchDenominator_at_branch_ne_zero K (i b k)
  have hMem := (original_coble_branch_field_point_mem_basicOpen_iff K (a K (i b k)) (z K) (D K b k)).mpr hD
  let hT := (principal_eq_corrected_g_open K).ge
  let eA := nativeDirectSubopenFrame hT (AS K t) a₀
  let eB := nativeDirectSubopenFrame hT (BS K d) b₀
  obtain ⟨r,hOld,hR,hW,hA,hB⟩ :=
    exists_original_coble_actual_Ei_cofinal_branch_refinement_with_cubic_neighbourhood
      K (v K) k d t P₀ (T K) _ y (D K b k) hx hy hMem U' hU' u₀ w₀ hJ hV eA eB
  exact ⟨r,hOld,hR,hW,
    hA.trans (native_direct_subopen_frame_nested (AS K t) hT r.leT a₀),
    hB.trans (native_direct_subopen_frame_nested (BS K d) hT r.leT b₀)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
