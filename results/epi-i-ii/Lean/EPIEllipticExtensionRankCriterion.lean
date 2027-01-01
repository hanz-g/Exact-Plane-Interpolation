import EPIEllipticExtensionNoLift

/-! The dimension of the global sections detects a nonsplit degree-one extension. -/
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


theorem nonsplit_of_one (R : ExtRow A B)
    (r : Module.finrank K (Cohomology A 0) = 1)
    (l : Module.finrank K (Cohomology B 0) = 1)
    (h : Module.finrank K Γ(R.E,⊤) = 1) :
    ¬ ∃ f : B ⟶ R.E, f ≫ R.p = 𝟙 B := by
  rintro ⟨f,p⟩
  have z := (cohomologyZeroBaseLinearEquiv K X R.E).finrank_eq.trans h
  let _ : FiniteDimensional K (Cohomology A 0) := .of_finrank_eq_succ r
  let _ : FiniteDimensional K (Cohomology R.E 0) := .of_finrank_eq_succ z
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=cohomologyMapBaseLinear K X R.i 0) (r.trans z.symm)).mp (cohomologyMap_injective R.i)
  have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank K (Cohomology B 0) by omega)
  obtain ⟨x,n⟩ := exists_ne (0 : Cohomology B 0)
  obtain ⟨a,t⟩ := (exact_cohomologyMap_cohomologyδ R.short 0 1 rfl x).mp
    (delta_of_lift R f p x)
  exact n (t.symm.trans ((exact_cohomologyMap_cohomologyMap R.short 0 a).mpr (onto a)))

end
end EPI.ExtRow
