import EPIPaperICriticalProperRelativeGlue
import EPIPaperICriticalActualRelativeAffineReesGlobalSections

/-! The actual structure map on the whole original X₀ of the constructed
DVR glue is an iso. The comparison uses exactly its affine Rees arm
and native chart open, not arbitrary-open or square-zero Γ assertions. -/

namespace EPIPaperI.CriticalOriginalProperRelativeX0StructureTop

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem appLE_top_iso_of_range {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (hr : f.opensRange = U) (hU : ⊤ ≤ f ⁻¹ᵁ U) :
    IsIso (f.appLE U ⊤ hU) := by
  let _ : IsIso (f.app U) := f.isIso_app U hr.ge
  let j : (⊤ : X.Opens) ⟶ f ⁻¹ᵁ U := homOfLE hU
  have hj : j = eqToHom (top_unique hU).symm := Subsingleton.elim _ _
  let _ : IsIso (X.presheaf.map j.op) := by
    rw [hj, eqToHom_op]
    exact Functor.map_isIso _ _
  exact inferInstanceAs (IsIso (f.app U ≫ X.presheaf.map j.op))

theorem original_proper_relative_structural_app_X0_isIso (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    IsIso ((originalRelativeTwoOpenProjection p hp).app (XZeroOpen (Base k))) := by
  let U := XZeroOpen (Base k)
  let π := originalRelativeTwoOpenProjection p hp
  let q := projection p
  let φ := xZeroParameterization (Base k)
  let j := originalRelativeTwoOpenLeft p hp
  let d₀ := originalRelativeTwoOpenRelativeData p hp
  let _ : IsOpenImmersion φ := xZeroParameterization_isOpenImmersion (Base k)
  let _ : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (originalRelativeTwoOpen_left_cartesian p hp) (properBaseLeft_openImmersion k)
  have hφ : φ.opensRange = U := by
    let e := projectiveXZeroAffineIso (Base k)
    have he : e.hom ≫ U.ι = φ :=
      projectiveXZeroAffineIso_hom_over_actual_plane (Base k)
    apply TopologicalSpace.Opens.ext
    change Set.range φ = (U : Set (OriginalProperPlane k))
    exact (congrArg (fun f : AffinePlane (Base k) ⟶ OriginalProperPlane k => Set.range f) he.symm).trans
      (congrArg (fun V : (OriginalProperPlane k).Opens => (V : Set (OriginalProperPlane k)))
        ((Scheme.Hom.opensRange_comp_of_isIso e.hom U.ι).trans (Scheme.Opens.opensRange_ι U)))
  have hj : j.opensRange = π ⁻¹ᵁ U := by
    have h : π ⁻¹ᵁ φ.opensRange = j.opensRange :=
      d₀.toBase_preimage_eq_opensRange_ι WalkingSpan.left
    rw [hφ] at h
    exact h.symm
  let T : (ActualRelativeRees p).Opens := ⊤
  let A : (AffinePlane (Base k)).Opens := ⊤
  have hφtop : A ≤ φ ⁻¹ᵁ U := top_le_xZeroParameterization_preimage (Base k)
  have hjtop : T ≤ j ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    rw [← hj, j.preimage_opensRange]
  have hqtop : T ≤ q ⁻¹ᵁ A := le_top
  have hqapp : q.appLE A T hqtop = q.appTop := Scheme.Hom.appLE_eq_app q
  let _ : IsIso (φ.appLE U A hφtop) := appLE_top_iso_of_range φ U hφ hφtop
  let _ : IsIso (j.appLE (π ⁻¹ᵁ U) T hjtop) := appLE_top_iso_of_range j _ hj hjtop
  have hq : Function.Bijective q.appTop := by
    let A₀ := (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv
    have h1 : Function.Bijective (q.appTop ∘ A₀) :=
      original_relative_affine_rees_top_coeff_bijective p hp
    exact (Function.Bijective.of_comp_iff q.appTop (ConcreteCategory.bijective_of_isIso A₀)).mp h1
  let _ : IsIso q.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hq
  have hSquare : π.app U ≫ j.appLE (π ⁻¹ᵁ U) T hjtop =
      φ.appLE U A hφtop ≫ q.appTop := by
    have h1 := Scheme.Hom.appLE_comp_appLE j π U (π ⁻¹ᵁ U) T le_rfl hjtop
    have h2 := Scheme.Hom.appLE_comp_appLE q φ U A T hφtop hqtop
    rw [Scheme.Hom.appLE_eq_app] at h1
    rw [hqapp] at h2
    exact h1.trans ((Scheme.Hom.congr_appLE _ (originalRelativeTwoOpen_left_over_plane p hp) U T _ _).trans h2.symm)
  let _ : IsIso (π.app U ≫ j.appLE (π ⁻¹ᵁ U) T hjtop) := by
    rw [hSquare]
    infer_instance
  exact IsIso.of_isIso_comp_right (π.app U) (j.appLE (π ⁻¹ᵁ U) T hjtop)

end
end EPIPaperI.CriticalOriginalProperRelativeX0StructureTop
