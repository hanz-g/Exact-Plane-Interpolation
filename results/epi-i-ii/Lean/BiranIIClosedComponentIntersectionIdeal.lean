import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The actual schematic intersection of closed components has the
sum of their defining ideals, with the original inclusion retained. -/
namespace BiranII.ClosedComponentIntersectionIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u

theorem closed_pullback_intersection_ker_eq_sup
    {X Y Z R : Scheme.{u}} (i : Y ⟶ X) (j : Z ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (a : R ⟶ Y) (b : R ⟶ Z) (H : IsPullback a b i j) :
    (a ≫ i).ker = i.ker ⊔ j.ker := by
  let J : X.IdealSheafData := i.ker ⊔ j.ker
  let d : J.subscheme ⟶ X := J.subschemeι
  have hd : d.ker = J := Scheme.IdealSheafData.ker_subschemeι J
  have hi : i.ker ≤ d.ker := (show i.ker ≤ J from le_sup_left).trans hd.ge
  have hj : j.ker ≤ d.ker := (show j.ker ≤ J from le_sup_right).trans hd.ge
  let a' := IsClosedImmersion.lift i d hi
  let b' := IsClosedImmersion.lift j d hj
  have ha' : a' ≫ i = d := IsClosedImmersion.lift_fac i d hi
  have hb' : b' ≫ j = d := IsClosedImmersion.lift_fac j d hj
  let e : J.subscheme ⟶ R := H.lift a' b' (ha'.trans hb'.symm)
  have he : e ≫ (a ≫ i) = d :=
    (Category.assoc e a i).symm.trans
      ((congrArg (· ≫ i) (H.lift_fst a' b' (ha'.trans hb'.symm))).trans ha')
  exact le_antisymm (((e.le_ker_comp (a ≫ i)).trans_eq
      (congrArg (fun g : J.subscheme ⟶ X => g.ker) he)).trans_eq hd)
    (sup_le (a.le_ker_comp i) ((b.le_ker_comp j).trans_eq
      (congrArg (fun g : R ⟶ X => g.ker) H.w.symm)))

theorem closed_pullback_intersection_is_named_sum_subscheme
    {X Y Z R : Scheme.{u}} (i : Y ⟶ X) (j : Z ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (a : R ⟶ Y) (b : R ⟶ Z) (H : IsPullback a b i j) :
    ∃ e : R ≅ (i.ker ⊔ j.ker).subscheme,
      e.hom ≫ (i.ker ⊔ j.ker).subschemeι = a ≫ i := by
  let J : X.IdealSheafData := i.ker ⊔ j.ker
  let d : J.subscheme ⟶ X := J.subschemeι
  let g : R ⟶ X := a ≫ i
  let _ : IsClosedImmersion a :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) H.flip inferInstance
  let _ : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (a ≫ i))
  let _ : IsClosedImmersion d := inferInstanceAs (IsClosedImmersion J.subschemeι)
  have h : g.ker = d.ker := (closed_pullback_intersection_ker_eq_sup i j a b H).trans
    (Scheme.IdealSheafData.ker_subschemeι J).symm
  let e : R ⟶ J.subscheme := IsClosedImmersion.lift d g h.ge
  have he : e ≫ d = g := IsClosedImmersion.lift_fac d g h.ge
  let _ : IsIso e := IsClosedImmersion.isIso_of_ker_eq g d e he h
  exact ⟨asIso e, he⟩

end
end BiranII.ClosedComponentIntersectionIdeal
