import BiranIINativeClosedIdealActualCohomology
import BiranIINativeFiniteSchematicUnionLineRow

/-! Exact Option-indexed actual component equivalence, on the original
closed ideal and the same induced ground; each branch uses the single
actual closed-ideal equivalence. No product is elaborated here. -/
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

def nativeUnionComponentIdeal : Option ι → X.IdealSheafData
  | none => I
  | some i => J i

def nativeUnionComponentCohomologyEquiv (d : ℕ) (o : Option ι) :
    let _ : (nativeUnionComponentIdeal I J o).subscheme.Over (Spec (CommRingCat.of k)) :=
      nativeClosedIdealActualGround k (nativeUnionComponentIdeal I J o)
    Cohomology (nativeUnionComponent I J M o) d ≃ₗ[k]
      Cohomology ((Scheme.Modules.pullback (nativeUnionComponentIdeal I J o).subschemeι).obj M) d :=
  match o with
  | none => nativeClosedIdealActualCohomologyEquiv k I M d
  | some i => nativeClosedIdealActualCohomologyEquiv k (J i) M d

end
end BiranII.NativeFiniteUnionComponentCohomology
