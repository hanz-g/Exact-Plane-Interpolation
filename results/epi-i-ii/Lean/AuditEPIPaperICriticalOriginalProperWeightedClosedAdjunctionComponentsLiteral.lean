import EPIPaperICriticalOriginalProperWeightedClosedAdjunctionComponents

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveMarks
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperWeightedClosedAdjunctionComponents
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem literal_closed_base_composite_unit_on_actual_X0_weighted_scheme
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (D : ℕ) (s : Γ(Proj.twistingSheaf (planeGrading (Base k)) (D : ℤ), XZeroOpen (Base k))) :
    let U := XZeroOpen (Base k)
    let L := Proj.twistingSheaf (planeGrading (Base k)) (D : ℤ)
    let f := EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate.original_weighted_closed_factors_to_X0 p hp n
    ((((restrictAdjunction U.ι).comp (pullbackPushforwardAdjunction f)).unit.app L).app U).hom s =
      (((pullbackPushforwardAdjunction f).unit.app (L.restrict U.ι)).app (U.ι ⁻¹ᵁ U)).hom
        ((((restrictAdjunction U.ι).unit.app L).app U).hom s) :=
  actual_weighted_closed_base_composite_app_X0 p hp n D s
