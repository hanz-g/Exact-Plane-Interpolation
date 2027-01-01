import BiranIINativeMarkedFatPointAffineQuotient
import BiranIIOriginalTauFirstPlaneLabels
import EPIPaperICriticalProperRelativeProjectiveX0Affine

/-! The selected field and selected actual E_i are unchanged. Once
the true original marked arrow has the registered X0 direction,
its n-thickening is exactly the corresponding polynomial jet quotient
over the very same native ordinary plane map. -/
namespace BiranII.SelectedOriginalPlaneFatPointQuotient
open AlgebraicGeometry CategoryTheory
open BiranII.NativeMarkedFatPointAffineQuotient BiranII.OriginalTauFirstPlaneLabels
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_selected_original_plane_fat_point_quotient
    (k : Type u) [Field k] {E : Scheme.{u}}
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (m : Spec (CommRingCat.of k) ⟶ E) [IsClosedImmersion m]
    (dir : Fin 2 → k) (d : ℕ)
    (hm : m ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval dir)) ≫ xZeroParameterization k) :
    let J := m.ker ^ d
    let L := RingHom.ker (MvPolynomial.eval dir)
    let q : Spec (CommRingCat.of (MvPolynomial (Fin 2) k ⧸ L ^ d)) ⟶
      Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) :=
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (L ^ d)))
    ∃ e : Spec (CommRingCat.of (MvPolynomial (Fin 2) k ⧸ L ^ d)) ≅ J.subscheme,
      e.hom ≫ J.subschemeι ≫ (w ≫ (tauFirstPlaneIso k).hom) =
        q ≫ xZeroParameterization k := by
  intro J L q
  let a := w ≫ (tauFirstPlaneIso k).hom
  let _ : IsIso a := by dsimp only [a]; infer_instance
  let _ : IsOpenImmersion (xZeroParameterization k) := xZeroParameterization_isOpenImmersion k
  let j := xZeroParameterization k ≫ inv a
  have hf : Spec.map (CommRingCat.ofHom (MvPolynomial.eval dir)) ≫ j = m := by
    apply (cancel_mono a).mp
    rw [Category.assoc,show j ≫ a = xZeroParameterization k by
      simp only [j,Category.assoc,IsIso.inv_hom_id,Category.comp_id]]
    exact hm.symm
  obtain ⟨e,h⟩ := actual_native_marked_fat_point_affine_quotient
    (CommRingCat.ofHom (MvPolynomial.eval dir)) m j hf d
  refine ⟨e,?_⟩
  change e.hom ≫ J.subschemeι ≫ a = q ≫ xZeroParameterization k
  rw [← Category.assoc,h,Category.assoc]
  simp only [j,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  rfl

end
end BiranII.SelectedOriginalPlaneFatPointQuotient
