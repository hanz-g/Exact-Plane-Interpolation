import BiranIINativeUnionSingleComponentCohomology
import Mathlib.LinearAlgebra.Pi

/-! The source split only: every group is native cohomology on the same X. No dependent changed ground appears. -/
namespace BiranII.NativeFiniteUnionComponentCohomology
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)

def nativeUnionComponentCohomologyOptionSplitEquiv (d : ℕ) :
    (∀ o : Option ι, Cohomology (nativeUnionComponent I J M o) d) ≃ₗ[k]
      (Cohomology (nativeUnionComponent I J M none) d × (∀ i, Cohomology (nativeUnionComponent I J M (some i)) d)) := LinearEquiv.piOptionEquivProd k
end
end BiranII.NativeFiniteUnionComponentCohomology
