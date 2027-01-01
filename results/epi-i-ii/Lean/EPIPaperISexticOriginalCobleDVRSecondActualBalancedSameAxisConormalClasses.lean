import EPIPaperISexticOriginalCobleDVRSecondActualNativeConormalClassRestriction
import EPIPaperISexticOriginalCobleWActualSameCellChosenRowConormal

/-! The genuine chosen Euler row ancestry already used for W gives the
very same rank-two pulled conormal classes on Gamma. Lift the existing
same-axis square equality to the actual original native modules on a
common first-family pair refinement, with no new coframe choices. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules BiranII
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
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q₀ : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q₀
private abbrev C (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (a i : Fin 2) :=
  OriginalCobleWActualEulerNativeRowChoice K A Q₀ P₀ a i
private abbrev R {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {a i : Fin 2}
    (S : C K A Q₀ P₀ a i) := originalCobleWActualEulerNativeChosenRow K S
variable {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {a i : Fin 2}
def originalCobleDVRSecondActualEulerConormalChosenClass
    (S : C K A Q₀ P₀ a i) : Γ(M K,(c K) ⁻¹ᵁ (R K S).affine.val) :=
  originalCobleDVRSecondActualNativeConormalClass K (v K) (R K S).affine
    ⟨(R K S).index.val,(R K S).index.property.1⟩

/-- Agreement of both chosen row classes separately on a true common
pair refinement in the same base-axis chart. The existing actual
ancestries and native square conormal equality are unchanged. -/
theorem original_Coble_DVR_second_actual_same_axis_Euler_conormal_classes
    (S₀ S₁ : C K A Q₀ P₀ a i)
    (r : OriginalCobleDVRSecondCentralPairIndex K (v K))
    (h₀ : r.U≤(R K S₀).affine) (h₁ : r.U≤(R K S₁).affine) :
    (M K).presheaf.map ((Opens.map (c K).base).map
        (homOfLE (show r.U.val≤(R K S₁).affine.val from h₁))).op
      (originalCobleDVRSecondActualEulerConormalChosenClass K S₁) =
    (M K).presheaf.map ((Opens.map (c K).base).map
        (homOfLE (show r.U.val≤(R K S₀).affine.val from h₀))).op
      (originalCobleDVRSecondActualEulerConormalChosenClass K S₀) := by
  exact (original_Coble_DVR_second_actual_native_conormal_classes_agree_on_common_pair
    K (v K) r h₁ h₀
    ⟨(R K S₁).index.val,(R K S₁).index.property.1⟩
    ⟨(R K S₀).index.val,(R K S₀).index.property.1⟩).mpr
      (original_Coble_W_actual_same_cell_chosen_rows_common_conormal K A Q₀ P₀ a i
        S₀ S₁ r.U h₀ h₁)

end EPIPaperISexticProj.E0AlgebraicSpecialization
