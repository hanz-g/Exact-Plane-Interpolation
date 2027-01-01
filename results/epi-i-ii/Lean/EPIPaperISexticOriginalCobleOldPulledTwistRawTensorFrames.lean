import EPIActualOpenModuleFrameAmbientBasis
import EPIPaperISexticOriginalCobleOldPulledTwistOpenFrame
import EPIPaperISexticOriginalCobleStrictTransformCore
import EPIPaperISexticOriginalCobleExceptionalRegularAtlas
import EPISchemeActualIdealTimesModuleRawFrameIso

/-! The actual pulled plane twist has scalar bases on subordinate actual
opens, so the raw tensor comparisons hold for both original ideals,
without importing the presheaf monoidal or named tensor library. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev M (n : ℤ) : (Y K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) n)
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev J := originalCobleOldExceptionalIdeal K

theorem originalCobleOld_pulled_twist_subordinate_scalar_basis (n : ℤ)
    (U : (Y K).Opens) (x : Y K) (hx : x ∈ U) :
    ∃ V : (Y K).Opens, V ≤ U ∧ x ∈ V ∧
      ∃ s : Γ(M K n,V), Function.Bijective (fun r : Γ(Y K,V) => r • s) := by
  obtain ⟨i,hi,⟨e⟩⟩ := originalCobleOld_pulled_plane_twist_locally_trivial K n x
  let T := (originalCobleGluedOldProjection K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K i)
  let V := U ⊓ T
  exact ⟨V,inf_le_left,⟨hx,hi⟩,
    EPI.ActualOpenModuleFrame.exists_ambient_basis_of_open_frame (M K n) T e V inf_le_right⟩

/-- The exact raw product comparisons for the original strict-transform
ideal and powers of the original exceptional ideal, on the same actual
subordinate open of the original old surface. -/
theorem originalCobleOld_pulled_twist_actual_raw_tensor_comparisons (n : ℤ)
    (U : (Y K).Opens) (x : Y K) (hx : x ∈ U) :
    ∃ V : (Y K).Opens, V ≤ U ∧ x ∈ V ∧
      Function.Bijective (productTensorToRaw (D K) (M K n) V) ∧
      ∀ t : ℕ, Function.Bijective (productTensorToRaw ((J K)^t) (M K n) V) := by
  obtain ⟨V,hVU,hxV,s,hs⟩ := originalCobleOld_pulled_twist_subordinate_scalar_basis K n U x hx
  exact ⟨V,hVU,hxV,(productTensorToRawEquivOfFrame (D K) (M K n) V s hs).bijective,
    fun t => (productTensorToRawEquivOfFrame ((J K)^t) (M K n) V s hs).bijective⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
