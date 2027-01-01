import Lean

/-! A typed reverse equality between the two independently checked
actual function endpoints, no arbitrary HEq application. -/
set_option autoImplicit false
namespace EPISharedActualOriginalRowEvalFunctionBridge
universe u
theorem heq_through_checked_reverse_eq
    (A B C : Sort u) (a : A) (b₀ b₁ : B) (c : C)
    (h₀ : HEq a b₁) (h : b₀=b₁) (h₁ : HEq b₀ c) : HEq a c :=
  HEq.trans h₀ (HEq.trans (heq_of_eq h.symm) h₁)
end EPISharedActualOriginalRowEvalFunctionBridge
