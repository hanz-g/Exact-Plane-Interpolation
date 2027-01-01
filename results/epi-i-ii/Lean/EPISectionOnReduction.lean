import EPIFibreSliceMap

/-! The value of a section of the reduced line bundle, with no
choice of a splitting on the ambient scheme. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Z : Scheme.{u}} (i : Z ⟶ X) (M : InvertibleSheaf X)

abbrev restrictLine : (pullback i).obj (reducedLine i M) ⟶ (pullback i).obj M.obj :=
  (pullback i).map (projection i M).hom ≫
    (pullbackPushforwardAdjunction i).counit.app ((pullback i).obj M.obj)

theorem restrict_reduce :
    (pullback i).map (reduceLine i M) ≫ restrictLine i M = 𝟙 _ := by
  have h : reduceLine i M ≫ (projection i M).hom = nativePushPullLineUnit i M.obj :=
    (Category.assoc _ _ _).trans (unit_factor i M)
  unfold restrictLine
  rw [← Functor.map_comp_assoc,h]
  exact (pullbackPushforwardAdjunction i).left_triangle_components M.obj

abbrev under (b : unitLine Z ⟶ (pullback i).obj M.obj) :=
  quotient i ≫ lift_equation i M b

def readOn : (unitLine X ⟶ reducedLine i M) ≃ (unitLine Z ⟶ (pullback i).obj M.obj) :=
  ((Iso.refl _).homCongr (projection i M)).trans (sectionAdj i _)

theorem readOn_apply (a : unitLine X ⟶ reducedLine i M) :
    readOn i M a = (pullbackObjUnitIso i).inv ≫ (pullback i).map a ≫ restrictLine i M := by
  unfold readOn sectionAdj restrictLine
  simp only [Equiv.trans_apply,Iso.homCongr_apply,Iso.refl_hom,Iso.refl_inv,
    Category.id_comp,Category.comp_id,Adjunction.homEquiv_symm_apply,Functor.map_comp,Category.assoc]

theorem read_under (b : unitLine Z ⟶ (pullback i).obj M.obj) :
    readOn i M (under i M b) = b := by
  let H := pullbackPushforwardAdjunction i
  let u := pullbackObjUnitIso i
  have z : H.homEquiv _ _ (u.hom ≫ b) = under i M b ≫ (projection i M).hom := by
    rw [Adjunction.homEquiv_naturality_right]
    unfold under lift_equation
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact congrArg (· ≫ (pushforward i).map b)
      ((pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom i).trans (pushforward_ε i).symm)
  have k : (pullback i).map (under i M b) ≫ restrictLine i M = u.hom ≫ b := by
    unfold restrictLine
    rw [← Functor.map_comp_assoc]
    exact (H.homEquiv _ _).symm_apply_eq.mpr z.symm
  rw [readOn_apply,k]
  exact u.inv_hom_id_assoc b

end
end EPI.ExtRow
