import EPIDirectionLinear
import EPILiftSectionCriterion

/-! On the central fibre the obstruction detects section liftability
without any vanishing hypothesis on the structure sheaf. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting Thickening
open BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {Y Z : Scheme.{u}} (j : Z ⟶ Y) {ε : Γ(Y,⊤)}
  (T : Thickening ε (central j)) (hp : T.p = quotient j)
  (N : InvertibleSheaf Y) {L : Z.Modules} (e : L ≅ (pullback j).obj N.obj)


include hp in
theorem direction_bijective [IsClosedImmersion j] (n : ℕ) :
    Function.Bijective (fun x => cohomologyMap (restrictLine j N ≫ e.inv) n
      (j.cohomologyPullback _ n x)) := by
  have h : Epi (T.overLine N).p := (T.overLine N).short.epi_g
  refine restrict_bij j (T.overLine N).p (projection j N).hom
    (line_reduction j N T hp) e.symm _ ?_ n (cohomologyAddEquivOfIso (projection j N) n).bijective
  rw [← Category.assoc,over_reduce j N T hp]
  erw [restrict_reduce j N,Category.id_comp]
  rfl

include hp in
theorem reduce_under (s : unitLine Z ⟶ (pullback j).obj N.obj) (v : Γ(N.obj,⊤)) :
    (N.obj.unitHomEquivTop.symm v : unitLine Y ⟶ N.obj) ≫ (T.overLine N).p = under j N s ↔
      j.pullbackSections N.obj ⊤ v = ((pullback j).obj N.obj).unitHomEquivTop s := by
  refine (cancel_mono (projection j N).hom).symm.trans ?_
  erw [Category.assoc,line_reduction j N T hp]
  have h : under j N s ≫ (projection j N).hom = quotient j ≫ (pushforward j).map s := by
    unfold under lift_equation
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [h,← lift_to_fibre]
  erw [((pullback j).obj N.obj).unitHomEquivTop.symm_apply_apply s]
  rfl

include hp in
theorem direction_zero [IsClosedImmersion j] (a : unitLine Z ⟶ L) :
    directionClass j T N e a = 0 ↔ ∃ v : Γ(N.obj,⊤),
      j.pullbackSections N.obj ⊤ v = ((pullback j).obj N.obj).unitHomEquivTop (a ≫ e.hom) := by
  let p := (cohomologyMap (restrictLine j N ≫ e.inv) 1).comp
    (j.cohomologyPullback _ 1)
  refine (map_eq_zero_iff p (direction_bijective j T hp N e 1).injective).trans ?_
  exact (boundary_vanish (T.overLine N) (under j N (a ≫ e.hom))).trans
    (exists_congr (reduce_under j T hp N (a ≫ e.hom)))

end
end EPI.ExtRow
