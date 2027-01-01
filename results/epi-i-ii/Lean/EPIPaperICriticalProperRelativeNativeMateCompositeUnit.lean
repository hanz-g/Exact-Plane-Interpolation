import EPIPaperICriticalProperRelativeTwistFrameMate

/-! The already proved original X₀ mate, specialized to the identity,
gives its exact composite-unit square. No evaluation at sections here. -/
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeNativeMateCompositeUnit
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameMate

set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (π : Y ⟶ PlaneProj R)
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_X0_composite_units (L : (PlaneProj R).Modules) :
    (upstairsAdj π).unit.app L ≫ (upstairsRight π).map
      ((originalRelativeOpenPullbackComparison π).hom.app L) =
    (baseAdj π).unit.app L ≫ (originalRelativeOpenRightComparison π).hom.app _ := by
  let A := upstairsAdj π
  let B := baseAdj π
  let N := (Scheme.Modules.pullback (originalRelativeOpenFactor π)).obj
    (L.restrict (XZeroOpen R).ι)
  let e : (Scheme.Modules.pullback π ⋙ restrictFunctor (W π).ι).obj L ⟶ N :=
    (originalRelativeOpenPullbackComparison π).hom.app L
  let r : (baseRight π).obj N ⟶ (upstairsRight π).obj N :=
    (originalRelativeOpenRightComparison π).hom.app N
  have hIdA : A.homEquiv L N (e ≫ 𝟙 N) = A.homEquiv L N e :=
    congrArg (fun g : (Scheme.Modules.pullback π ⋙ restrictFunctor (W π).ι).obj L ⟶ N =>
      A.homEquiv L N g) (Category.comp_id e)
  have hIdB : B.homEquiv L N (𝟙 N) = B.unit.app L := B.homEquiv_id L
  exact (A.homEquiv_unit L N e).symm.trans
    (hIdA.symm.trans ((originalRelativeOpenMate_homEquiv π L N (𝟙 N)).trans
      (congrArg (fun g : L ⟶ (baseRight π).obj N => g ≫ r) hIdB)))

end EPIPaperI.CriticalProperRelativeNativeMateCompositeUnit
