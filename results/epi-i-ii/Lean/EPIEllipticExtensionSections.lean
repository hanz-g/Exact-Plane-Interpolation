import EPIEllipticExtensionDualVanishing

/-! A surjective connecting map between two lines identifies every section of the extension with a section of its distinguished subline. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}


theorem sections_from_subline (R : ExtRow A B)
    (l : Module.finrank K (Cohomology B 0) = 1)
    (r : Module.finrank K (Cohomology A 1) = 1)
    (h : Subsingleton (Cohomology R.E 1)) :
    Function.Bijective (cohomologyδ R.short 0 1 rfl) ∧
    Function.Bijective (cohomologyMap R.i 0) := by
  let d : Cohomology B 0 →ₗ[K] Cohomology A 1 :=
    cohomologyδBaseLinear K X R.short 0 1 rfl
  let _ : FiniteDimensional K (Cohomology B 0) := .of_finrank_eq_succ l
  let _ : FiniteDimensional K (Cohomology A 1) := .of_finrank_eq_succ r
  have s : Function.Surjective d := cohomologyδ_surjective R.short 0 1 rfl h
  have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=d) (l.trans r.symm)).mpr s
  refine ⟨⟨i,s⟩,cohomologyMap_injective R.i,fun y => ?_⟩
  apply (exact_cohomologyMap_cohomologyMap R.short 0 y).mp
  apply i
  rw [map_zero]
  exact (exact_cohomologyMap_cohomologyδ R.short 0 1 rfl _).mpr ⟨y,rfl⟩

end
end EPI.ExtRow
