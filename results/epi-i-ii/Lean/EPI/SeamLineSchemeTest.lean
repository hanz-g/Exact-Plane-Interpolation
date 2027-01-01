import EPI.SeamLineSchemeLaurent

/-! The scheme recognizes exactly the two parameter transitions, including over nonreduced algebras. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable (φ ψ : Polynomial K →ₐ[K] A)
theorem crossing :
    pull φ ≫ chart K 0 = pull ψ ≫ chart K 1 ↔ φ X * ψ X = 1 := by
  refine ⟨left_right φ ψ,fun h => ?_⟩
  obtain ⟨f,a,b⟩ := extension_inv φ ψ h
  rw [← a,← b,pull_comp,pull_comp,Category.assoc,Category.assoc,(intersection K).w]

theorem within (i : Fin 2) :
    pull φ ≫ chart K i = pull ψ ≫ chart K i ↔ φ X = ψ X := by
  rw [cancel_mono]
  exact ⟨fun h => DFunLike.congr_fun (pull_injective h) _,fun h => by rw [Polynomial.algHom_ext h]⟩

theorem test (i k : Fin 2) :
    pull φ ≫ chart K i = pull ψ ≫ chart K k ↔ MixedInverse.Transition i k (φ X) (ψ X) := by
  by_cases m : i = k
  · subst k
    simpa [MixedInverse.Transition] using within φ ψ i
  fin_cases i <;> fin_cases k
  · exact (m rfl).elim
  · exact crossing φ ψ
  · rw [eq_comm]
    exact (crossing ψ φ).trans (by rw [mul_comm];rfl)
  · exact (m rfl).elim

end
end EPI.Incidence.Coble.LineScheme
