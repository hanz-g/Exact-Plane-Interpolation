import EPIEllipticExtensionMarkedScalar

/-! Degree-zero endomorphisms of a line are tested after tensoring by its inverse. -/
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
    (s : unitLine X ≅ F.functor.obj B)


include s in
theorem line_iso (b : Module.finrank K (Cohomology (unitLine X) 0) = 1)
    (f : B ⟶ B) (n : f ≠ 0) : IsIso f := by
  let g := s.hom ≫ F.functor.map f ≫ s.inv
  have nz : g ≠ 0 := by
    intro z
    apply n
    apply F.functor.map_injective
    rw [F.functor.map_zero]
    apply (cancel_mono s.inv).mp
    apply (cancel_epi s.hom).mp
    rw [zero_comp,comp_zero]
    exact z
  let _ := unit_iso b g nz
  have e : F.functor.map f = s.inv ≫ g ≫ s.hom := by
    simp [g]
  have hi : IsIso (F.functor.map f) := by rw [e]; infer_instance
  exact isIso_of_reflects_iso f F.functor

end
end EPI.ExtRow
