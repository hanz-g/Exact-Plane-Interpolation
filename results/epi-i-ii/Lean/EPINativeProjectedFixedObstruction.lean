import EPINativeFixedRowConnectingMap
/-! Rigid native projected obstruction for the actual ideal tensor and an endpoint-fixed extension. Its definition is the literal composition of the connecting map and the actual inclusion on cohomology. -/

namespace EPI.NativeProjectedFixedObstruction
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyδBaseLinear)
open scoped AlgebraicGeometry
universe u

def map
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A B : X.Modules} (D : X.IdealSheafData) (R : EPI.ExtRow A B) :
    Γ(B ⊗ D.sheaf,⊤) →ₗ[k] Cohomology A 1 :=
    (cohomologyδBaseLinear k X R.short 0 1 rfl).comp
      ((cohomologyMapBaseLinear k X (B ◁ D.sheafι ≫ (ρ_ B).hom) 0).comp
        (cohomologyZeroBaseLinearEquiv k X (B ⊗ D.sheaf)).symm.toLinearMap)

theorem actual_native_projected_fixed_obstruction_eq
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A B : X.Modules} (D : X.IdealSheafData) (R S : EPI.ExtRow A B) (e : R.E ≅ S.E) (he : R.Fixed S e) :
    map k D R = map k D S := by
  let m₀ := (cohomologyMapBaseLinear k X (B ◁ D.sheafι ≫ (ρ_ B).hom) 0).comp
    (cohomologyZeroBaseLinearEquiv k X (B ⊗ D.sheaf)).symm.toLinearMap
  have h := EPI.NativeFixedRowConnectingMap.actual_native_fixed_row_connecting_map k R S e he
  exact congrArg (fun g : Cohomology B 0 →ₗ[k] Cohomology A 1 => g.comp m₀) h

end
end EPI.NativeProjectedFixedObstruction
