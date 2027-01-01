import EPIPaperICommonApplicationMarkedZeroIso

/-! An ideal whose zero scheme avoids one component of a schematic union comes entirely from the other. The conclusion is equality of ideals. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {X Y S B : Scheme.{u}}
variable {W : Scheme.{u}} {l : X ⟶ Y} {w : W ⟶ Y}
    [IsClosedImmersion l] [IsClosedImmersion w] {I : Y.IdealSheafData}

theorem off_bridge (h : l.ker ⊓ w.ker = ⊥) (e : I.comap w = ⊤) :
    (I.comap l).map l = I := by
  have k := map_comap_of_isClosedImmersion I w
  rw [e,map_top] at k
  rw [map_comap_of_isClosedImmersion]
  apply sup_eq_left.mpr
  calc
    l.ker = l.ker * ⊤ := (mul_top _).symm
    _ = l.ker * I ⊔ l.ker * w.ker := by rw [← Scheme.IdealSheafData.mul_inf,k]
    _ ≤ I ⊔ (l.ker ⊓ w.ker) := by
      apply sup_le_sup
      · exact Scheme.IdealSheafData.le_def.mpr fun _ => Ideal.mul_le_right
      · exact Scheme.IdealSheafData.le_def.mpr fun _ => Ideal.mul_le_inf
    _ = I := by rw [h,sup_bot_eq]

theorem cut_from_old (h : l.ker ⊓ w.ker = ⊥) (e : I.comap w = ⊤)
    {u : Y ⟶ S} {v : X ⟶ S} (b : l ≫ u = v)
    (f : IsIso ((I.comap l).subschemeι ≫ v)) :
    IsIso (I.subschemeι ≫ u) := by
  let k := (I.comap l).subschemeι ≫ l
  have a : I.subschemeι.ker = k.ker := I.ker_subschemeι.trans (off_bridge h e).symm
  let j := IsClosedImmersion.lift I.subschemeι k a.le
  have : IsIso j := IsClosedImmersion.isIso_lift _ _ a
  have d : j ≫ I.subschemeι = k := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (j ≫ I.subschemeι ≫ u) := by
    rw [← Category.assoc,d,show k = (I.comap l).subschemeι ≫ l from rfl,Category.assoc,b]
    exact f
  exact IsIso.of_isIso_comp_left j _

end
end EPI.Incidence.Coble.TwoWeights.Applications
