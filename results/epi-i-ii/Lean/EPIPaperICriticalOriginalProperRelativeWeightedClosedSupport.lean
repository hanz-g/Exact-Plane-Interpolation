import EPIPaperICriticalProperRelativeGlue
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! For the actual proper full-DVR projection, the weighted closed
subscheme is inside the true X₀ preimage. Its native module adjunction
unit is zero on top iff it is zero on that actual open. This proves
local detection only, without a global surjectivity assertion. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeWeightedPullback
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeGlue

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev actualWeightedOnProperRelative (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (originalRelativeTwoOpenGlued p hp).IdealSheafData :=
  (originalProjectiveWeightedBase p n).comap (originalRelativeTwoOpenProjection p hp)

abbrev actualXZeroPreimageOnProperRelative (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    (originalRelativeTwoOpenGlued p hp).Opens :=
  (originalRelativeTwoOpenProjection p hp) ⁻¹ᵁ XZeroOpen (Base k)

theorem original_proper_full_DVR_weighted_closed_preimage_X0_top (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (actualWeightedOnProperRelative p hp n).subschemeι ⁻¹ᵁ
      actualXZeroPreimageOnProperRelative p hp = ⊤ := by
  let J := actualWeightedOnProperRelative p hp n
  let π := originalRelativeTwoOpenProjection p hp
  let W := actualXZeroPreimageOnProperRelative p hp
  change J.subschemeι ⁻¹ᵁ W = ⊤
  apply le_antisymm le_top
  intro z _
  have hz : J.subschemeι z ∈ (J.support : Set (originalRelativeTwoOpenGlued p hp)) := by
    rw [← J.range_subschemeι]
    exact ⟨z, rfl⟩
  change J.subschemeι z ∈
    (((originalProjectiveWeightedBase p n).comap π).support :
      Set (originalRelativeTwoOpenGlued p hp)) at hz
  rw [Scheme.IdealSheafData.support_comap] at hz
  change π (J.subschemeι z) ∈ (originalProjectiveWeightedBase p n).support at hz
  change π (J.subschemeι z) ∈ XZeroOpen (Base k)
  exact original_projective_weighted_support_in_actual_X0 p n hz

theorem original_proper_full_DVR_weighted_unit_top_zero_iff_X0 (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (M : (originalRelativeTwoOpenGlued p hp).Modules) (s : Γ(M, ⊤)) :
    (((pullbackPushforwardAdjunction (actualWeightedOnProperRelative p hp n).subschemeι).unit.app M).app
      ⊤ s = 0) ↔
    (((pullbackPushforwardAdjunction (actualWeightedOnProperRelative p hp n).subschemeι).unit.app M).app
      (actualXZeroPreimageOnProperRelative p hp)
      (M.presheaf.map (homOfLE le_top).op s) = 0) := by
  let Y := originalRelativeTwoOpenGlued p hp
  let J := actualWeightedOnProperRelative p hp n
  let i := J.subschemeι
  let W := actualXZeroPreimageOnProperRelative p hp
  let r : W ⟶ (⊤ : Y.Opens) := homOfLE le_top
  let Q := (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)
  let η : M ⟶ Q := (pullbackPushforwardAdjunction i).unit.app M
  have heq : i ⁻¹ᵁ W = i ⁻¹ᵁ (⊤ : Y.Opens) :=
    (original_proper_full_DVR_weighted_closed_preimage_X0_top p hp n).trans (i.preimage_top).symm
  have hr : ((TopologicalSpace.Opens.map i.base).map r) = eqToHom heq := Subsingleton.elim _ _
  have hi : IsIso (Q.presheaf.map r.op) := by
    change IsIso (((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)).presheaf.map r.op)
    rw [pushforward_obj_presheaf_map, hr, eqToHom_op]
    exact Functor.map_isIso _ _
  let a := Q.presheaf.map r.op
  let _ : IsIso a := hi
  have hnat := ConcreteCategory.congr_hom (η.mapPresheaf.naturality r.op) s
  change (η.app W).hom ((M.presheaf.map r.op).hom s) = a.hom ((η.app ⊤).hom s) at hnat
  change (η.app ⊤).hom s = 0 ↔ (η.app W).hom ((M.presheaf.map r.op).hom s) = 0
  rw [hnat]
  exact ⟨fun h => (congrArg a.hom h).trans (map_zero a.hom),
    fun h => (ConcreteCategory.bijective_of_isIso a).injective (h.trans (map_zero a.hom).symm)⟩

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
