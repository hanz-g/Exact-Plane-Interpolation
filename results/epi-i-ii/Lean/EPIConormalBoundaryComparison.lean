import EPIConormalExtensionClass
import EPISectionPullbackBoundary

/-! The class of a conormal row from a commuting diagram of sheaves.
No identity of cohomology classes, or of their coordinates, is a
hypothesis. Use the quotient map whose value at 1 is fixed by evaluation. -/
namespace EPI.ActualNormalConnecting.LineExtension
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} {A Q : X.Modules}
variable (D : ExtRow A Q) (a : unitLine X ⟶ Q) (g : Y ⟶ X) (L : InvertibleSheaf Y)

abbrev twist := L.tensorRightDualEquivalence.functor

def reduced (r : (pullback g).obj A ⟶ L.obj.dual) :
    Cohomology L.obj.dual 1 :=
  cohomologyMap r 1 (g.cohomologyPullback A 1 (cohomologyδ D.short 0 1 rfl (element a)))

abbrev quotientArrow : (pullback g).obj (unitLine X) ⟶ (twist L).obj L.obj :=
  (pullbackObjUnitIso g).hom ≫ (trivialization L).hom

theorem comparison (r : (pullback g).obj A ⟶ L.obj.dual) (R : Rows L)
    (m : (pullback g).obj (D.along a).E ⟶ (twist L).obj R.E)
    (hi : (pullback g).map (D.along a).i ≫ m =
      (r ≫ (unitor L).inv) ≫ (twist L).map R.i)
    (hp : m ≫ (twist L).map R.p =
      (pullback g).map (D.along a).p ≫ quotientArrow g L) :
    reduced D a g L r = value L R := by
  let φ : (D.along a).sc.map (pullback g) ⟶ R.sc.map (twist L) :=
    ShortComplex.homMk (r ≫ (unitor L).inv) m (quotientArrow g L) hi.symm hp
  have h := through_section g D a (R.short.map_of_exact (twist L)) φ
    (trivialization L).hom rfl
  let x := g.cohomologyPullback A 1 (cohomologyδ D.short 0 1 rfl (element a))
  let e := cohomologyAddEquivOfIso (unitor L) 1
  apply e.symm.injective
  unfold value
  refine Eq.trans ?_ (e.symm_apply_apply _).symm
  refine Eq.trans ?_ h
  change (cohomologyFunctor Y 1).map (unitor L).inv
      ((cohomologyFunctor Y 1).map r x) =
    (cohomologyFunctor Y 1).map (r ≫ (unitor L).inv) x
  exact congrArg (fun t : (cohomologyFunctor Y 1).obj ((pullback g).obj A) ⟶
      (cohomologyFunctor Y 1).obj ((twist L).obj (unitLine Y)) => t x)
    ((cohomologyFunctor Y 1).map_comp r (unitor L).inv).symm

end
end EPI.ActualNormalConnecting.LineExtension
