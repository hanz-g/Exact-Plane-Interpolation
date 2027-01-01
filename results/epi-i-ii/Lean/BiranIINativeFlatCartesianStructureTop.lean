import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Degree-zero structure comparison for an actual flat Cartesian square over affine bases, via
the genuine pushout of rings of sections. This is precisely the H⁰ input required for the
literal origin Rees extension, without derived base change. -/
namespace BiranII.NativeFlatCartesianStructureTop
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_flat_cartesian_structure_top_isIso
    {X Y S T : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    (a : T ⟶ S) [Flat a] (g : Y ⟶ X) (H : IsPullback g q p a)
    [CompactSpace X] [QuasiSeparatedSpace X]
    (hS : IsAffineOpen (⊤ : S.Opens)) (hT : IsAffineOpen (⊤ : T.Opens))
    (hp : IsIso p.appTop) : IsIso q.appTop := by
  let _ : IsIso p.appTop := hp
  have hST : (⊤ : T.Opens) ≤ a ⁻¹ᵁ ⊤ := by simp
  have hSX : (⊤ : X.Opens) ≤ p ⁻¹ᵁ ⊤ := by simp
  have hY : (⊤ : Y.Opens) = g ⁻¹ᵁ ⊤ ⊓ q ⁻¹ᵁ ⊤ := by simp
  have hP := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H hST hSX hY
    hS hT isCompact_univ isQuasiSeparated_univ
  have hpush := (isIso_pushoutSection_iff H hST hSX hY).mp hP
  let _ : IsIso (p.appLE ⊤ ⊤ hSX) := by
    erw [Scheme.Hom.appLE_eq_app]
    exact hp
  have h := hpush.isIso_inr_of_isIso
  erw [Scheme.Hom.appLE_eq_app] at h
  exact h

end
end BiranII.NativeFlatCartesianStructureTop
