import EPIPaperIOriginalTenNativeH0RankCertificates

open BiranII EPIPaperI.OriginalTenNativeH0FiniteDegree

namespace EPIPaperI.OriginalTenNativeH0RankCertificates.Literal

universe u

theorem one_single_original_rank_open_for_all_certified_orders_and_degrees
    (K : Type u) [Field K] [CharZero K] :
    ∃ P : MvPolynomial (Fin 10 × Bool) K,
      (∃ p : Fin 10 → K × K, MvPolynomial.eval (components p) P ≠ 0) ∧
      ∀ p : Fin 10 → K × K, MvPolynomial.eval (components p) P ≠ 0 →
        Function.Injective p ∧ ∀ m : ℕ, m ≤ 25 → ∀ D : ℕ,
          originalTenNativeH0Finrank (fun i => (p i).1) (fun i => (p i).2) (fun _ => m) D =
            (D + 1) * (D + 2) / 2 - 10 * (m * (m + 1) / 2) := by
  obtain ⟨P, hP, h⟩ := actual_ten_native_H0_first25_on_one_principal_open K
  refine ⟨P, hP, fun p hp => ⟨(h p hp).1, fun m hm D => ?_⟩⟩
  exact ((h p hp).2 m hm D).trans
    (congrArg₂ (fun x y : ℕ => x - 10 * y) (tri_formula (D + 1)) (tri_formula m))

end EPIPaperI.OriginalTenNativeH0RankCertificates.Literal
