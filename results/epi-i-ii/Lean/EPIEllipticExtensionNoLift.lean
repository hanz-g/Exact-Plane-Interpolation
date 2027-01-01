import EPIEllipticExtensionGenusOne

/-! If the quotient splits, the untwisted connecting map vanishes. Surjectivity alone rules out a splitting. -/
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


theorem delta_of_lift (R : ExtRow A B) (r : B ⟶ R.E) (p : r ≫ R.p = 𝟙 B)
    (z : Cohomology B 0) : cohomologyδ R.short 0 1 rfl z = 0 := by
  apply (exact_cohomologyMap_cohomologyδ R.short 0 1 rfl z).mpr
  refine ⟨cohomologyMap r 0 z,?_⟩
  change (cohomologyFunctor X 0).map R.p ((cohomologyFunctor X 0).map r z) = z
  have u := (cohomologyFunctor X 0).map_comp r R.p
  rw [p,CategoryTheory.Functor.map_id] at u
  exact congrArg (fun j => j z) u.symm

theorem nonsplit_of_onto (R : ExtRow A B) (h : Module.finrank K (Cohomology A 1) = 1)
    (s : Function.Surjective (cohomologyδ R.short 0 1 rfl)) :
    ¬ ∃ f : B ⟶ R.E, f ≫ R.p = 𝟙 B := by
  rintro ⟨f,e⟩
  have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank K (Cohomology A 1) by omega)
  obtain ⟨x,n⟩ := exists_ne (0 : Cohomology A 1)
  obtain ⟨z,hz⟩ := s x
  exact n (hz.symm.trans (delta_of_lift R f e z))

end
end EPI.ExtRow
