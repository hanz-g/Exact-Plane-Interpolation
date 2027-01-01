import EPISharedNilpotentDefect
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace EPIShared
noncomputable section
set_option autoImplicit false
open LinearMap Module
variable {K X F S Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup F] [Module K F]
  [AddCommGroup S] [Module K S] [AddCommGroup Z] [Module K Z]

theorem coupled (L : X →ₗ[K] F × S) [FiniteDimensional K (range L)]
    (T : X →ₗ[K] X) (R : X →ₗ[K] Z)
    (U : Submodule K F) (V : Submodule K S) [FiniteDimensional K U] [FiniteDimensional K V]
    (stable : ∀ x, L x = 0 → L (T x) = 0)
    (lift : ∀ x, L x = 0 → R x = 0)
    (central : ∀ x, R (T x) = 0)
    (previous : ∀ x, L (T x) = 0 → (L x).1 ∈ U ∧ (L x).2 ∈ V) :
    finrank K (range R) ≤ finrank K U + finrank K V := by
  let e : U × V →ₗ[K] F × S := U.subtype.prodMap V.subtype
  have h := obstruction_rank L T R (range e) stable lift central (by
    intro x hx
    obtain ⟨a,b⟩ := previous x hx
    exact ⟨(⟨_,a⟩,⟨_,b⟩),rfl⟩)
  exact h.trans (finrank_range_le e |>.trans_eq (Module.finrank_prod ..))

end
end EPIShared
