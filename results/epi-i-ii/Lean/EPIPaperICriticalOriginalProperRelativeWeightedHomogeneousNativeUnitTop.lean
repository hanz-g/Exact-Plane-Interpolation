import EPIPaperICriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0
import EPIPaperICriticalOriginalFullDVRSameHomogeneousAtSitesIff

/-! For one genuine homogeneous form on the original proper full-DVR
family, its actual native pullback vanishes on the true weighted closed
subscheme iff its original generic ordered atSites column is zero. This
does not claim every upstairs section has been descended here. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0
open EPIPaperI.CriticalOriginalRelativeNativeCutMarkedPower
open EPIPaperI.CriticalActualGenericProjectiveJetsToSecondSection
open EPIPaperI.CriticalOriginalFullDVRSameHomogeneousAtSitesIff

set_option autoImplicit false
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

def actual_homogeneous_native_pullAtTop (p : Marks k)
    (hp : Function.Injective (centralMarks p)) {D : ℕ} (H : planeGrading (Base k) D) :
    Γ((Scheme.Modules.pullback (originalRelativeTwoOpenProjection p hp)).obj
      (Twist (Base k) (D : ℤ)), ⊤) :=
  let π := originalRelativeTwoOpenProjection p hp
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  M.presheaf.map (homOfLE (Scheme.Hom.preimage_top π).ge).op
    (((pullbackPushforwardAdjunction π).unit.app (Twist (Base k) (D : ℤ))).app ⊤
      (Proj.toTwistingSheaf (planeGrading (Base k)) rfl ⊤ H))

theorem actual_homogeneous_native_pullAtTop_restrict_X0 (p : Marks k)
    (hp : Function.Injective (centralMarks p)) {D : ℕ} (H : planeGrading (Base k) D) :
    let π := originalRelativeTwoOpenProjection p hp
    let W := actualXZeroPreimageOnProperRelative p hp
    let L := Twist (Base k) (D : ℤ)
    let M := (Scheme.Modules.pullback π).obj L
    M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (actual_homogeneous_native_pullAtTop p hp H) =
      ((pullbackPushforwardAdjunction π).unit.app L).app (XZeroOpen (Base k))
        (actual_X0_homogeneous_restriction H) := by
  let X := PlaneProj (Base k)
  let Y := originalRelativeTwoOpenGlued p hp
  let π := originalRelativeTwoOpenProjection p hp
  let U := XZeroOpen (Base k)
  let W : Y.Opens := π ⁻¹ᵁ U
  let L := Twist (Base k) (D : ℤ)
  let M := (Scheme.Modules.pullback π).obj L
  let η := (pullbackPushforwardAdjunction π).unit.app L
  let s : Γ(L, ⊤) := Proj.toTwistingSheaf (planeGrading (Base k)) rfl ⊤ H
  let v : U ⟶ (⊤ : X.Opens) := homOfLE le_top
  let a : (⊤ : Y.Opens) ⟶ π ⁻¹ᵁ (⊤ : X.Opens) := homOfLE (Scheme.Hom.preimage_top π).ge
  let b : W ⟶ (⊤ : Y.Opens) := homOfLE le_top
  have h : b ≫ a = (TopologicalSpace.Opens.map π.base).map v := Subsingleton.elim _ _
  have hc : M.presheaf.map a.op ≫ M.presheaf.map b.op =
    ((Scheme.Modules.pushforward π).obj M).presheaf.map v.op := by
    rw [pushforward_obj_presheaf_map, ← Functor.map_comp, ← op_comp, h]
  have hn := ConcreteCategory.congr_hom (η.mapPresheaf.naturality v.op) s
  change M.presheaf.map b.op (M.presheaf.map a.op (η.app ⊤ s)) =
    η.app U (L.presheaf.map v.op s)
  exact (ConcreteCategory.congr_hom hc (η.app ⊤ s)).trans hn.symm

theorem original_proper_homogeneous_native_closed_unit_top_zero_iff_atSites
    (e : Base k →+* K) (he : Function.Injective e) (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    let π := originalRelativeTwoOpenProjection p hp
    let J := actualWeightedOnProperRelative p hp n
    let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
    (((pullbackPushforwardAdjunction J.subschemeι).unit.app M).app
      ⊤ (actual_homogeneous_native_pullAtTop p hp H) = 0) ↔
      BiranII.atSites n (fun i => (e (p i).1, e (p i).2)) (D + 1)
        (originalGenericProjectiveJetCoefficients e H) = 0 := by
  let M := (Scheme.Modules.pullback (originalRelativeTwoOpenProjection p hp)).obj
    (Twist (Base k) (D : ℤ))
  let s := actual_homogeneous_native_pullAtTop p hp H
  have h0 := original_proper_full_DVR_weighted_unit_top_zero_iff_X0 p hp n M s
  have h1 := actual_homogeneous_native_pullAtTop_restrict_X0 p hp H
  have h2 := actual_original_closed_unit_of_homogeneous_X0_zero_iff p hp n H
  change M.presheaf.map (homOfLE
    (le_top : actualXZeroPreimageOnProperRelative p hp ≤ ⊤)).op s = _ at h1
  rw [h1] at h0
  exact h0.trans (h2.trans
    ((original_weighted_product_mem_iff_all_same_mark_powers p hp n _).trans
      (original_full_DVR_marked_powers_iff_generic_atSites e he p n H)))

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop
