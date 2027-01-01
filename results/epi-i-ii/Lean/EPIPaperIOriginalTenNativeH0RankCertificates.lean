import EPIPaperIOriginalTenNativeH0FiniteDegree
import EPI.First25

/-! Theorem A consumes a rank certificate on the *same* roster. The finite unconditional
principal-open result and all-order conditional result are separate. Neither is asserted for the
special Coble roster. -/
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalTenNativeH0RankCertificates

open BiranII EPIPaperI.OriginalTenNativeH0FiniteDegree

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actual_ten_native_H0_first25_on_one_principal_open :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      ∀ m, m ≤ 25 → ∀ D,
        originalTenNativeH0Finrank (fun i => (p i).1) (fun i => (p i).2) (fun _ => m) D =
          tri (D + 1) - 10 * tri m := by
  obtain ⟨P, hP, h⟩ := EPI.Ten.certified_open K
  refine ⟨P, hP, fun p hp => ⟨(h p hp).1, fun m hm D => ?_⟩⟩
  have hd := (original_ten_native_H0_finite_and_jet_finrank
    (fun i => (p i).1) (fun i => (p i).2) (fun _ => m) (h p hp).1 D).2
  exact hd.trans ((h p hp).2 m hm D).1

theorem actual_ten_native_H0_very_general_of_all_original_critical_witnesses [Uncountable K]
    (w : ∀ m : ℕ, PaperOneEndpoints.CriticalWitnesses K (fun _ : Fin 10 => m)) :
    ∃ P : (ℕ × ℕ) → MvPolynomial (Fin 10 × Bool) K,
      (∀ U : (Fin 10 → K × K) → Prop, principalGood U →
        ∃ p, U p ∧ ∀ a, MvPolynomial.eval (components p) (P a) ≠ 0) ∧
      ∀ p, (∀ a, MvPolynomial.eval (components p) (P a) ≠ 0) →
        Function.Injective p ∧ ∀ m D : ℕ,
          originalTenNativeH0Finrank (fun i => (p i).1) (fun i => (p i).2) (fun _ => m) D =
            tri (D + 1) - 10 * tri m ∧
          ((2*D+3)^2 + 9 = 10*(2*m+1)^2 →
            Function.Bijective (atSites (fun _ : Fin 10 => m) p (D+1))) := by
  obtain ⟨P, hMeets, h⟩ := PaperOneEndpoints.tenVeryGeneral (K := K) w
  refine ⟨P, hMeets, fun p hp => ⟨(h p hp).1, fun m D => ?_⟩⟩
  have hd := (original_ten_native_H0_finite_and_jet_finrank
    (fun i => (p i).1) (fun i => (p i).2) (fun _ => m) (h p hp).1 D).2
  exact ⟨hd.trans ((h p hp).2 m D).1, ((h p hp).2 m D).2⟩

end EPIPaperI.OriginalTenNativeH0RankCertificates
