import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-! The affine chart function-field equivalence is compatible
with the actual open-immersion pullback, on each original polynomial.
This identifies the order of that polynomial on the same projective
surface with its genuine principal-prime order on the chart. -/
namespace EPI.NativeAffineChartFractionCoordinates
open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (CommRingCat.of k))]

theorem actual_native_affine_chart_fraction_coordinate_pullback
    (j : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion j] [IsDominant j]
    (hj : j ≫ (Y ↘ Spec (CommRingCat.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (a : R) :
    j.functionFieldMap
      ((j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)).symm
        (algebraMap R (FractionRing R) a)) =
      algebraMap R (Spec (CommRingCat.of R)).functionField a := by
  let A := Spec (CommRingCat.of R)
  let U : Y.Opens := j ''ᵁ ⊤
  let _ : Nonempty U := ⟨⟨j (genericPoint A),⟨_,trivial,rfl⟩⟩⟩
  let _ : Nonempty (⊤ : A.Opens) := ⟨⟨genericPoint A,trivial⟩⟩
  let c : Γ(Y,U) := (j.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)
  let e := j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)
  have hc : (j.appIso ⊤).hom c = (Scheme.ΓSpecIso (CommRingCat.of R)).inv a :=
    Iso.inv_hom_id_apply _ _
  have hread : e (Y.germToFunctionField U c) = algebraMap R (FractionRing R) a := by
    calc
      _ = algebraMap R (FractionRing R) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom
          ((j.appIso ⊤).hom c)) :=
        j.functionFieldAlgEquivOfIsOpenImmersion_germToFunctionField hj (FractionRing R) c
      _ = _ := by rw [hc,Iso.inv_hom_id_apply]
  have he : e.symm (algebraMap R (FractionRing R) a) = Y.germToFunctionField U c :=
    (congrArg e.symm hread).symm.trans (e.symm_apply_apply _)
  have hcomp : (j.appIso ⊤).hom ≫ A.germToFunctionField ⊤ =
      Y.germToFunctionField U ≫ j.functionFieldMap := by
    rw [Scheme.Hom.appIso_hom']
    exact j.appLE_germToFunctionField U ⊤ _
  change j.functionFieldMap (e.symm (algebraMap R (FractionRing R) a)) = _
  rw [he]
  calc
    _ = A.germToFunctionField ⊤ ((j.appIso ⊤).hom c) :=
      (ConcreteCategory.congr_hom hcomp c).symm
    _ = A.germToFunctionField ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) :=
      congrArg (A.germToFunctionField ⊤) hc
    _ = _ := TauCeti.germToFunctionField_ΓSpecIso_inv R a

/-- Every codimension-one point of the affine chart is a literal
codimension-one point of the target scheme; its order on every
polynomial in the selected fraction-field coordinates is unchanged. -/
theorem actual_native_affine_chart_fraction_coordinate_order
    [IsLocallyNoetherian Y] [IsNoetherianRing R]
    (j : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion j] [IsDominant j]
    (hj : j ≫ (Y ↘ Spec (CommRingCat.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (z : CodimensionOnePoint (Spec (CommRingCat.of R))) :
    ∃ y : CodimensionOnePoint Y, (y : Y) = j (z : Spec (CommRingCat.of R)) ∧
      ∀ a : R,
        Y.ord ((j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)).symm
          (algebraMap R (FractionRing R) a)) y =
        (Spec (CommRingCat.of R)).ord (algebraMap R (Spec (CommRingCat.of R)).functionField a) z := by
  let y : CodimensionOnePoint Y := ⟨j (z : Spec (CommRingCat.of R)),
    (coheight_eq_of_isOpenImmersion j).trans z.property⟩
  refine ⟨y,rfl,?_⟩
  intro a
  let f := (j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)).symm
    (algebraMap R (FractionRing R) a)
  calc
    _ = (Spec (CommRingCat.of R)).ord (j.functionFieldMap f) z :=
      (TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap j f z).symm
    _ = _ := congrArg (fun g : (Spec (CommRingCat.of R)).functionField =>
      (Spec (CommRingCat.of R)).ord g z)
        (actual_native_affine_chart_fraction_coordinate_pullback j hj a)

end
end EPI.NativeAffineChartFractionCoordinates
