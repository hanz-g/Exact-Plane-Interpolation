import BiranIIPointedEtaleGraphRoster
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Restrict the actual finite pointed etale pullback to one affine neighbourhood of the same distinguished rational point. All original projection and point equations remain on that exact chosen chart. -/
namespace BiranII.OriginalAffinePointedEtaleCommonBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.PointedEtaleGraphRoster
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {T : Scheme.{u}} (o : Spec (CommRingCat.of k) ⟶ T)
variable (n : ℕ) (F : Fin n → PointedEtaleOver o)

theorem actual_common_pointed_etale_affine_base :
    let C := commonPointedEtale o n F
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ C.cover.obj)
      (z : Spec (CommRingCat.of k) ⟶ Spec R),
      IsOpenImmersion j ∧ z ≫ j = C.cover.point ∧
      Etale (j ≫ C.cover.base) ∧ z ≫ (j ≫ C.cover.base) = o ∧
      (∀ a, (j ≫ C.projection a) ≫ (F a).base = j ≫ C.cover.base) ∧
      (∀ a, z ≫ (j ≫ C.projection a) = (F a).point) := by
  intro C
  obtain ⟨R,j,hj,y,hy⟩ := Scheme.exists_Spec_apply_eq (C.cover.point (⊥ : PrimeSpectrum k))
  let _ : IsOpenImmersion j := hj
  let _ : Etale C.cover.base := C.cover.etale
  have hrange : Set.range C.cover.point ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    have hx : x = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    rw [hx]
    exact ⟨y,hy⟩
  let z : Spec (CommRingCat.of k) ⟶ Spec R := IsOpenImmersion.lift j C.cover.point hrange
  have hz : z ≫ j = C.cover.point := IsOpenImmersion.lift_fac j C.cover.point hrange
  refine ⟨R,j,z,hj,hz,inferInstance,?_,?_,?_⟩
  · rw [← Category.assoc,hz,C.cover.point_over]
  · intro a
    rw [Category.assoc,C.projection_over a]
  · intro a
    rw [← Category.assoc,hz,C.point_projection a]
end
end BiranII.OriginalAffinePointedEtaleCommonBase
