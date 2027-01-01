import EPIPaperISexticOriginalCobleDVRSecondActualEulerPrincipalPrescribedCubicContact

/-! Both original ordered contacts on one arbitrary actual weighted polynomial chart.
Use the already strict one-contact geometry on the same given coefficient
isomorphism, pair, and native frames. No canonical G, F, or canonical chart
is unfolded. The stored proposition records the five literal conditions. -/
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
private abbrev z : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K (v K) d t
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private abbrev S := OriginalCobleGluedOldArm K
private abbrev p (k : Fin 10) := CategoryTheory.Limits.pullback.fst
  (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder k))
private abbrev j₀ := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private theorem principal_eq_corrected_g_open : T₁ K=(T K).val :=
  originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s

structure OriginalCobleActualEulerPrincipalPrescribedContactFields
    (d t : ℕ) (P₀ : P K d t) (b : Bool) (k : Fin 10) (U' : (S K).Opens)
    (u₀ w₀ : Γ(S₂ K,(T K).val))
    (a₀ : O (T₁ K).toScheme ≅ (AS K t).restrict (T₁ K).ι)
    (b₀ : O (T₁ K).toScheme ≅ (BS K d).restrict (T₁ K).ι)
    (r : originalCobleActualEulerPrescribedContactRefinement K d t P₀ b k) : Prop where
  oldContained : (j₀ K)⁻¹ᵁ r.r.chart.A.val≤U'
  radius : r.r.chart.radius = (S₂ K).presheaf.map (homOfLE r.leT).op u₀
  oldEquation : r.r.chart.oldEquation = (S₂ K).presheaf.map (homOfLE r.leT).op w₀
  sourceFrame : r.r.sourceFrame = nativeDirectSubopenFrame
    (r.leT.trans (principal_eq_corrected_g_open K).ge) (AS K t) a₀
  targetFrame : r.r.targetFrame = nativeDirectSubopenFrame
    (r.leT.trans (principal_eq_corrected_g_open K).ge) (BS K d) b₀

theorem exists_original_coble_actual_Euler_both_principal_prescribed_contacts_in_old_neighbourhood
    (d t : ℕ) (P₀ : P K d t)
    (hP : P₀.affine.inv≫P₀.U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K)
    (k : Fin 10) (U' : (S K).Opens)
    (hU' : ∀ b : Bool, p K k (originalCobleGammaAOrderedContactToExceptional K (i b k) (z K))∈U')
    (u₀ w₀ : Γ(S₂ K,(T K).val))
    (hJ : (J K).ideal (T K)=Ideal.span {u₀}) (hV : (V K).ideal (T K)=Ideal.span {w₀})
    (a₀ : O (T₁ K).toScheme ≅ (AS K t).restrict (T₁ K).ι)
    (b₀ : O (T₁ K).toScheme ≅ (BS K d).restrict (T₁ K).ι) :
    ∃ r : ∀ b : Bool, originalCobleActualEulerPrescribedContactRefinement K d t P₀ b k,
      ∀ b : Bool, OriginalCobleActualEulerPrincipalPrescribedContactFields
        K d t P₀ b k U' u₀ w₀ a₀ b₀ (r b) := by
  have hExist (b : Bool) :
      ∃ r : originalCobleActualEulerPrescribedContactRefinement K d t P₀ b k,
        OriginalCobleActualEulerPrincipalPrescribedContactFields K d t P₀ b k U' u₀ w₀ a₀ b₀ r := by
    obtain ⟨r,hOld,hR,hW,hA,hB⟩ :=
      exists_original_coble_actual_Euler_principal_prescribed_contact_in_old_neighbourhood
        K d t P₀ hP e he b k U' (hU' b) u₀ w₀ hJ hV a₀ b₀
    exact ⟨r,⟨hOld,hR,hW,hA,hB⟩⟩
  exact Classical.axiomOfChoice hExist

end EPIPaperISexticProj.E0AlgebraicSpecialization
