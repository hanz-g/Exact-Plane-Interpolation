import BiranIINativeUnionSingleComponentCohomology
import Mathlib.LinearAlgebra.Pi

/-! The true some-label product: each component is exactly the checked single closed-ideal ground-linear map (the some branch of B). No Option-dependent target. -/
namespace BiranII.NativeFiniteUnionComponentCohomology
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)

def nativeUnionVerticalComponentCohomologyProductEquiv (d : ℕ) :
    (∀ i, Cohomology (nativeUnionComponent I J M (some i)) d) ≃ₗ[k]
      (∀ i, Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) d) := LinearEquiv.piCongrRight fun i => nativeClosedIdealActualCohomologyEquiv k (J i) M d
end
end BiranII.NativeFiniteUnionComponentCohomology
