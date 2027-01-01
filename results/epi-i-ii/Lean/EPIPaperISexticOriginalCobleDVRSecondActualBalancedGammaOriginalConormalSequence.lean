import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaGlobalTauMonomials
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaGlobalOldMonomials

/-! The selected Coble arc in Paper I §13.3 realizes the balanced
literal original conormal sequence of Lemma 2.4:
 O_Gamma → O_Gamma(2)⊕O_Gamma(2) → O_Gamma(4),
 with maps (-X²,Z²) and (Z²,X²). Both isomorphisms use the SAME
actual original marked family and normalized Euler row choices.
We keep the genuine short exact native sequence as an additional
conclusion. This theorem does not claim arbitrary moving sextic arcs. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev N : (G K).Modules :=
  (Scheme.Modules.pullback (originalCobleActualStrictTransformInclusion K)).obj
    (originalCobleStrictTransformIdeal K).sheaf
private abbrev L (n : ℤ) := originalCobleActualBalancedGammaNamedLine K n

theorem original_Coble_DVR_second_actual_selected_balanced_conormal_sequence :
    ∃ e₂ : (L K 2⊞L K 2)≅M K, ∃ e₄ : L K 4≅N K,
      originalCobleDVRSecondConormalGlobalTauArrow K (v K)=
        originalCobleDVRSecondActualBalancedGammaMonomialTauLift K≫e₂.hom ∧
      e₂.hom≫originalCobleDVRSecondConormalGlobalOldMap K (v K)=
        originalCobleDVRSecondActualBalancedGammaMonomialOldDesc K≫e₄.hom ∧
      (originalCobleDVRSecondActualConormalShortComplex K (v K)).ShortExact := by
  obtain ⟨A⟩ := originalCobleDVRActualGammaAEulerFrameData_nonempty K
  obtain ⟨Q⟩ := originalCobleDVRActualGammaAFiniteEulerOrderedData_nonempty K A
  obtain ⟨P⟩ := originalCobleDVRActualGammaAReciprocalEulerOrderedData_nonempty K A Q
  exact ⟨originalCobleDVRSecondActualBalancedGammaConormalIso K A Q P,
    originalCobleDVRSecondActualBalancedGammaOldLineIso K A Q P,
    original_Coble_DVR_second_actual_balanced_Gamma_global_tau_is_monomial_pair K A Q P,
    original_Coble_DVR_second_actual_balanced_Gamma_global_old_is_monomial_pair K A Q P,
    original_Coble_DVR_second_actual_conormal_global_short_exact K (v K)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
