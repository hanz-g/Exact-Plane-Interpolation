import BiranIIOriginalBinaryDiagonalExample

namespace BiranII.OriginalBinaryDiagonalExample.LiteralAudit
open BiranII Module LinearMap
set_option autoImplicit false
noncomputable section

theorem literal_actual_original_binary_diagonal_line_example
    {K : Type*} [Field K] [CharZero K]
    (W : Submodule K (Fin 2 → K)) (hW : finrank K W = 1) :
    (∃ P : MvPolynomial ((Fin 2 × Bool) × Bool) K,
      (∃ g : Fin 2 → (K × K) ≃ₗ[K] (K × K),
        MvPolynomial.eval (components (frameEntries g)) P ≠ 0) ∧
      ∀ g : Fin 2 → (K × K) ≃ₗ[K] (K × K),
        MvPolynomial.eval (components (frameEntries g)) P ≠ 0 →
      finrank K ((W.map (binaryColumns (g 0 (0,1)) (g 0 (1,0)) 1)) ⊓
        (W.map (binaryColumns (g 1 (0,1)) (g 1 (1,0)) 1)) : Submodule K (Fin 2 → K)) = 0) ∧
    ∀ g : (K × K) ≃ₗ[K] (K × K),
      finrank K ((W.map (binaryColumns (g (0,1)) (g (1,0)) 1)) ⊓
        (W.map (binaryColumns (g (0,1)) (g (1,0)) 1)) : Submodule K (Fin 2 → K)) = 1 :=
  actual_original_binary_diagonal_line_example W hW

end
end BiranII.OriginalBinaryDiagonalExample.LiteralAudit
