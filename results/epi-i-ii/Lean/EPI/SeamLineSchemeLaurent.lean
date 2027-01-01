import EPI.SeamLineSchemePushout

/-! Equality across the two charts forces a Laurent-valued lift, with a converse. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable (φ ψ : Polynomial K →ₐ[K] A)
theorem left_right (h : pull φ ≫ chart K 0 = pull ψ ≫ chart K 1) :
    φ X * ψ X = 1 := by
  let g := (intersection K).lift _ _ h
  obtain ⟨f,t⟩ := Spec.map_surjective g
  have l : (CommRingCat.ofHom (inc K).toRingHom) ≫ f = CommRingCat.ofHom φ.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp,t]
    exact (intersection K).lift_fst _ _ h
  have r : (CommRingCat.ofHom (opposite K).toRingHom) ≫ f = CommRingCat.ofHom ψ.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp,t]
    exact (intersection K).lift_snd _ _ h
  have x : f.hom (inc K X) = φ X := congrArg (fun p => p.hom X) l
  have y : f.hom (opposite K X) = ψ X := congrArg (fun p => p.hom X) r
  rw [← x,← y,opposite_X,← map_mul,inverse,map_one]

theorem extension_inv (h : φ X * ψ X = 1) :
    ∃ f : Common K →ₐ[K] A, f.comp (inc K) = φ ∧ f.comp (opposite K) = ψ := by
  have t : IsUnit (φ X) :=
    isUnit_of_mul_isUnit_left (show IsUnit (φ X * ψ X) by rw [h]; exact isUnit_one)
  obtain ⟨f,x⟩ := ParameterOpen.localized φ X t
  change f.comp (inc K) = φ at x
  refine ⟨f,x,Polynomial.algHom_ext ?_⟩
  apply t.mul_left_cancel
  rw [h,AlgHom.comp_apply,opposite_X,← x,AlgHom.comp_apply,← map_mul,inverse,map_one]

end
end EPI.Incidence.Coble.LineScheme
