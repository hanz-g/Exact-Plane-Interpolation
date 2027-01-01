import BiranIIPlaneLaurentFractionCode
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Clear the literal monomial denominator of a finite Laurent cochain.
This realizes a Laurent primitive on an actual Proj chart using an actual
polynomial numerator, with no replacement coefficient field. -/
namespace BiranII.PlaneLaurentFiniteDenominator
open MvPolynomial Finset
open BiranII.PlaneLaurentFractionCode
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [CommRing k]

theorem plane_finite_laurent_exists_literal_common_denominator
    (m : Fin 3 →₀ ℕ) (F : (Fin 3 → ℤ) →₀ k) (B : ℕ)
    (hF : ∀ e ∈ F.support, ∀ i : Fin 3, m i = 0 → 0 ≤ e i) :
    ∃ N : ℕ, B ≤ N ∧ ∃ P : MvPolynomial (Fin 3) k, planeFractionLaurent (N • m) P = F := by
  classical
  let N : ℕ := B + ∑ e ∈ F.support, ∑ i : Fin 3, Int.toNat (-e i)
  have hB : B ≤ N := Nat.le_add_right _ _
  have hRange : (↑F.support : Set (Fin 3 → ℤ)) ⊆ Set.range (planeFractionExponent (N • m)) := by
    intro e he
    have hp (i : Fin 3) : 0 ≤ e i + ((N • m) i : ℤ) := by
      by_cases hm : m i = 0
      · have h := hF e he i hm
        simpa only [Finsupp.nsmul_apply, nsmul_eq_mul, hm, mul_zero, Nat.cast_zero, add_zero] using h
      · have hn : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr hm
        have hMul : N ≤ N * m i := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left N hn
        have hCast : (N : ℤ) ≤ ((N • m) i : ℤ) := by
          simp only [Finsupp.nsmul_apply, nsmul_eq_mul]
          exact_mod_cast hMul
        have hI : Int.toNat (-e i) ≤ ∑ j : Fin 3, Int.toNat (-e j) :=
          Finset.single_le_sum (f := fun j : Fin 3 => Int.toNat (-e j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hE : (∑ j : Fin 3, Int.toNat (-e j)) ≤
            ∑ d ∈ F.support, ∑ j : Fin 3, Int.toNat (-d j) :=
          Finset.single_le_sum (f := fun d : Fin 3 → ℤ => ∑ j : Fin 3, Int.toNat (-d j))
            (fun _ _ => Nat.zero_le _) he
        have hN : Int.toNat (-e i) ≤ N :=
          (hI.trans hE).trans (Nat.le_add_left _ _)
        by_cases h0 : 0 ≤ e i
        · omega
        · have hi : (Int.toNat (-e i) : ℤ) = -e i := Int.toNat_of_nonneg (by omega)
          have hN' : (Int.toNat (-e i) : ℤ) ≤ N := by exact_mod_cast hN
          omega
    let d : Fin 3 →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (fun i => Int.toNat (e i + ((N • m) i : ℤ)))
    refine ⟨d, ?_⟩
    funext i
    change (Int.toNat (e i + ((N • m) i : ℤ)) : ℤ) - ((N • m) i : ℤ) = e i
    rw [Int.toNat_of_nonneg (hp i), add_sub_cancel_right]
  obtain ⟨P,hP⟩ := (Finsupp.mem_range_embDomain_iff (planeFractionExponent (N • m)) F).mpr hRange
  exact ⟨N,hB,AddMonoidAlgebra.ofCoeff P,hP⟩

end
end BiranII.PlaneLaurentFiniteDenominator
