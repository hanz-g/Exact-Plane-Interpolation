import EPIConormalRigidComparison
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
/-! Endpoint-fixed comparison of actual extensions identifies the full un-twisted base-linear connecting maps. This is the actual H⁰(B)→H¹(A) map, not only a tensor-dual extension class at a distinguished generator. -/

namespace EPI.NativeFixedRowConnectingMap
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyδBaseLinear
  cohomologyδ cohomologyMap cohomologyδBaseLinear_apply cohomologyδ_naturality)
open scoped AlgebraicGeometry
universe u

theorem actual_native_fixed_row_connecting_map
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A B : X.Modules} (R S : EPI.ExtRow A B)
    (e : R.E ≅ S.E) (he : R.Fixed S e) :
    cohomologyδBaseLinear k X R.short 0 1 rfl =
      cohomologyδBaseLinear k X S.short 0 1 rfl := by
  let φ : R.sc ⟶ S.sc :=
    ShortComplex.homMk (𝟙 A) e.hom (𝟙 B)
      ((Category.id_comp S.i).trans he.1.symm)
      (he.2.trans (Category.comp_id R.p).symm)
  ext x
  have h := cohomologyδ_naturality R.short S.short φ 0 1 rfl x
  change cohomologyMap (𝟙 A) 1 (cohomologyδ R.short 0 1 rfl x) =
    cohomologyδ S.short 0 1 rfl (cohomologyMap (𝟙 B) 0 x) at h
  rw [cohomologyMap_id A 1,cohomologyMap_id B 0] at h
  exact (cohomologyδBaseLinear_apply k X R.short 0 1 rfl x).trans
    (h.trans (cohomologyδBaseLinear_apply k X S.short 0 1 rfl x).symm)

end
end EPI.NativeFixedRowConnectingMap
