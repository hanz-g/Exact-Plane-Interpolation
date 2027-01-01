import EPIPaperISexticOriginalCobleDVRSecondActualNativeConormalClass
import EPIPaperISexticOriginalCobleWActualGammaASameAffineHorizontalRows
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedPairExact

/-! The finite and reciprocal coframes on the SAME chosen original
Gamma_A first-family affine U have the exact horizontal y² scale as
native pulled conormal sections, not just as fibre projective ratios.
Reuse the true original two-row square identities and actual pair. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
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
private abbrev J (A : D K) := (I K).ideal (U K A)
private abbrev W (A : D K) := (c K) ⁻¹ᵁ (U K A).val
private abbrev F (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q : F K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q
variable (A : D K) (Q : F K A) (P₀ : P K A Q)

def originalCobleDVRSecondActualGammaAConormalFinitePair :
    OriginalCobleDVRSecondCentralPairIndex K (v K) := by
  let hP := original_coble_actual_GammaA_first_unit_open_has_point K A
  let x := Classical.choose hP
  have hx := Classical.choose_spec hP
  have H := original_Coble_DVR_GammaA_ordered_native_pair_exact K A Q
  exact ⟨U K A,Q.t,Q.s,
    originalCobleDVRFirst_nonempty_affine_sections_domain K (v K) (U K A) x hx,
    Q.ht,H.1,H.2.1,H.2.2⟩

private abbrev row (t : actualReesIndex (J K A)) : Γ(M K,W K A) :=
  originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A) ⟨t.val,t.property.1⟩

private abbrev y := originalCobleDVRActualGammaAFrameUnitSection K A A.y

/-- On the genuine full Gamma_A, both chosen reciprocal native Euler
row classes are exactly y² times the same finite native row class. -/
theorem original_Coble_DVR_second_actual_GammaA_balanced_horizontal_classes :
    let ybar : Γ(G K,W K A) := (c K).app (U K A).val (y K A)
    row K A (originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K A Q P₀) =
      ybar^2 • row K A Q.s ∧
    row K A P₀.s =
      ybar^2 • row K A (originalCobleDVRActualGammaAFiniteCorrectedNativeRow K A Q) := by
  let ybar : Γ(G K,W K A) := (c K).app (U K A).val (y K A)
  let r := originalCobleDVRSecondActualGammaAConormalFinitePair K A Q
  let Z := originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A)
  have hPow : (show Γ(G K,W K A) from (c K).app (U K A).val ((y K A)^2))=ybar^2 :=
    map_pow ((c K).app (U K A).val).hom _ _
  have h (s t : actualReesIndex (J K A))
      (hEq : s.val-(y K A)^2*t.val∈(J K A)^2) :
      row K A s=ybar^2 • row K A t := by
    let p : J K A := ⟨s.val,s.property.1⟩
    let q : J K A := ⟨t.val,t.property.1⟩
    have hClass : Z p=Z ((y K A)^2 • q) := by
      exact (original_Coble_DVR_second_actual_native_conormal_class_eq K (v K) r
        p ((y K A)^2 • q)).mpr hEq
    have hSmul := original_Coble_DVR_second_actual_native_conormal_class_smul K (v K) (U K A)
      ((y K A)^2) q
    exact hClass.trans (hSmul.trans (congrArg (fun a : Γ(G K,W K A) => a • Z q) hPow))
  obtain ⟨h₀,h₁⟩ := original_Coble_W_actual_GammaA_same_affine_horizontal_rows K A Q P₀
  exact ⟨h _ _ h₀,h _ _ h₁⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
