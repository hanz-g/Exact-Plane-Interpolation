import EPIPaperICommonNormalDualUniform093
import EPIConormalBoundaryComparison

/-! I, 2.6. Read off the conormal extension from a dual diagram by one boundary. -/

namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.Coble.NormalPencil
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Read off the conormal extension from a dual diagram by one boundary. -/
variable {A : X.Modules}

/-- Boundary of the unit for a tangent extension. -/
def boundaryOne (D : ExtRow A (unitLine X)) : Cohomology A 1 :=
  cohomologyδ D.short 0 1 rfl (element (𝟙 (unitLine X)))

variable (g : Y ⟶ X) (L : InvertibleSheaf Y)
  (D : ExtRow A (unitLine X)) (R : LineExtension.Rows L)
  (r : (pullback g).obj A ⟶ L.obj.dual)

theorem boundary_comparison
    (l : L.tensorRightDualEquivalence.functor.obj (unitLine Y) ≅ L.obj.dual)
    (m : (pullback g).obj D.E ⟶ L.tensorRightDualEquivalence.functor.obj R.E)
    (hi : (pullback g).map D.i ≫ m =
      (r ≫ l.inv) ≫ L.tensorRightDualEquivalence.functor.map R.i)
    (hp : m ≫ L.tensorRightDualEquivalence.functor.map R.p =
      (pullback g).map D.p ≫ LineExtension.quotientArrow g L) :
    (cohomologyAddEquivOfIso l 1).symm
      (cohomologyMap r 1 (g.cohomologyPullback A 1 (boundaryOne D))) =
      R.boundary (F := L.tensorRightDualEquivalence) (LineExtension.trivialization L) := by
  let φ : D.sc.map (pullback g) ⟶ R.sc.map (LineExtension.twist L) :=
    ShortComplex.homMk (r ≫ l.inv) m (LineExtension.quotientArrow g L) hi.symm hp
  have t := g.cohomologyMap_cohomologyPullback_cohomologyδ D.short
    (R.short.map_of_exact (LineExtension.twist L)) φ rfl (element (𝟙 (unitLine X)))
  have h : cohomologyMap (r ≫ l.inv) 1 (g.cohomologyPullback A 1 (boundaryOne D)) =
      R.boundary (F := L.tensorRightDualEquivalence) (LineExtension.trivialization L) := by
    refine t.trans ?_
    exact congrArg (cohomologyδ (R.short.map_of_exact (LineExtension.twist L)) 0 1 rfl)
      (pull_one g (LineExtension.trivialization L).hom)
  refine Eq.trans ?_ h
  let x := g.cohomologyPullback A 1 (boundaryOne D)
  change (cohomologyFunctor Y 1).map l.inv
      ((cohomologyFunctor Y 1).map r x) =
    (cohomologyFunctor Y 1).map (r ≫ l.inv) x
  exact congrArg (fun t : (cohomologyFunctor Y 1).obj ((pullback g).obj A) ⟶
      (cohomologyFunctor Y 1).obj (L.tensorRightDualEquivalence.functor.obj (unitLine Y)) => t x)
    ((cohomologyFunctor Y 1).map_comp r l.inv).symm
end

end
end EPI.Incidence.NormalDirections.Tangent
