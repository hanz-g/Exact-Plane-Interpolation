import EPIPaperISexticOriginalCobleDVRSecondActualConormalEulerPairNativeBasis
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaAHorizClasses
import EPIPaperISexticOriginalCobleWActualEulerNativeRowChoice

/-! Both actual chosen finite/reciprocal row records on the SAME
Gamma_A original unit-cut first-family affine U give native conormal
bases. The exact Q/P pairs and coefficient lifts are those used for
the original Euler product, not another abstract decomposition. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualConormalEulerRowLinearBasis
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev F (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q : F K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q
variable (A : D K) (Q : F K A)
private abbrev R := Γ(Y K,(U K A).val)
private abbrev J := (I K).ideal (U K A)
private abbrev B := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev W := (c K) ⁻¹ᵁ (U K A).val
private abbrev q := Ideal.Quotient.mk (J K A)
private abbrev δ := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev δ' := originalCobleDVRActualGammaAReciprocalEulerDelta K A
private abbrev rF := originalCobleDVRSecondActualGammaAConormalFinitePair K A Q

def originalCobleDVRSecondActualGammaAConormalReciprocalPair
    (P₀ : P K A Q) : OriginalCobleDVRSecondCentralPairIndex K (v K) := by
  have H := original_Coble_DVR_GammaA_reciprocal_ordered_native_pair_exact K A Q P₀
  exact ⟨U K A,Q.t,P₀.s,(rF K A Q).domain,Q.ht,H.1,H.2.1,H.2.2⟩

theorem original_Coble_DVR_second_actual_balanced_GammaA_finite_native_basis
    (X : ∀ i : Fin 2, OriginalCobleWActualGammaARow K A Q i) :
    Function.Bijective (fun a : Γ(G K,W K A) × Γ(G K,W K A) =>
      a.1 • originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A)
        ⟨(X 0).index.val,(X 0).index.property.1⟩ +
      a.2 • originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A)
        ⟨(X 1).index.val,(X 1).index.property.1⟩) := by
  let l : Fin 2 → R K A := fun i => (X i).right
  let m : Fin 2 → R K A := fun i => (X i).left
  let Z : Fin 2 → J K A := fun i => ⟨(X i).index.val,(X i).index.property.1⟩
  let r := rF K A Q
  have hZ (i : Fin 2) : (Z i).val=l i*Q.t.val+m i*Q.s.val :=
    (X i).index_eq.trans (add_comm _ _)
  have hCoeff (i : Fin 2) : (q K A (l i),q K A (m i)) =
      EulerConormalRowCoefficients false i (1:B K A) 0 (δ K A) := by
    fin_cases i
    · apply Prod.ext
      · simpa [EulerConormalRowCoefficients,l] using (X 0).right_read
      · simpa [EulerConormalRowCoefficients,m] using (X 0).left_read
    · apply Prod.ext
      · simpa [EulerConormalRowCoefficients,l] using (X 1).right_read
      · simpa [EulerConormalRowCoefficients,m] using (X 1).left_read
  exact original_Coble_DVR_second_actual_Euler_native_conormal_pair_basis K (v K)
    r false 1 0 (δ K A) Z l m hZ hCoeff

theorem original_Coble_DVR_second_actual_balanced_GammaA_reciprocal_native_basis
    (P₀ : P K A Q)
    (X : ∀ i : Fin 2, OriginalCobleWActualGammaAReciprocalRow K A Q P₀ i) :
    Function.Bijective (fun a : Γ(G K,W K A) × Γ(G K,W K A) =>
      a.1 • originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A)
        ⟨(X 0).index.val,(X 0).index.property.1⟩ +
      a.2 • originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A)
        ⟨(X 1).index.val,(X 1).index.property.1⟩) := by
  let l : Fin 2 → R K A := fun i => (X i).right
  let m : Fin 2 → R K A := fun i => (X i).left
  let Z : Fin 2 → J K A := fun i => ⟨(X i).index.val,(X i).index.property.1⟩
  let r := originalCobleDVRSecondActualGammaAConormalReciprocalPair K A Q P₀
  have hZ (i : Fin 2) : (Z i).val=l i*Q.t.val+m i*P₀.s.val :=
    (X i).index_eq.trans (add_comm _ _)
  have hCoeff (i : Fin 2) : (q K A (l i),q K A (m i)) =
      EulerConormalRowCoefficients true i (1:B K A) 0 (δ' K A) := by
    fin_cases i
    · apply Prod.ext
      · simpa [EulerConormalRowCoefficients,l] using (X 0).right_read
      · simpa [EulerConormalRowCoefficients,m] using (X 0).left_read
    · apply Prod.ext
      · simpa [EulerConormalRowCoefficients,l] using (X 1).right_read
      · simpa [EulerConormalRowCoefficients,m] using (X 1).left_read
  exact original_Coble_DVR_second_actual_Euler_native_conormal_pair_basis K (v K)
    r true 1 0 (δ' K A) Z l m hZ hCoeff

end EPIPaperISexticProj.E0AlgebraicSpecialization
