import BiranIIInterpolation
import Mathlib.Data.Nat.Choose.Basic

/-! Paper I, Theorem A: the literal binomial dimension and square evaluation-map conclusion from
exact interpolation. This uses the very same labelled Hasse atSites map and its existing
kernel/onto theorems; no new sample rank, geometric construction, or finite computation. -/
noncomputable section
namespace EPI.CobleOriginalPlaneExactSquareEvaluation
open BiranII
set_option autoImplicit false
universe u v

theorem original_plane_tri_eq_binomial (D : ℕ) :
    tri D = (D+1).choose 2 := by
  rw [tri_formula, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm D (D+1)]

theorem original_ten_equal_jetLength_binomial (m : ℕ) :
    jetLength (fun _ : Fin 10 => m) = 10*(m+1).choose 2 := by
  unfold jetLength
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    original_plane_tri_eq_binomial]

variable {K : Type u} [Field K] {ι : Type v} [Fintype ι]

/-- Exact finite square jets are the very same linear evaluation
    map, not merely abstract isomorphic spaces. -/
theorem actual_atSites_linearEquiv_of_exact_square
    (n : ι → ℕ) (p : ι → K × K) (D : ℕ)
    (hsq : tri D=jetLength n) (he : planeExact n p D) :
    ∃ e : Lower K D ≃ₗ[K] Targets K n, e.toLinearMap = atSites n p D := by
  have hZero : planeDim n p D=0 := by
    unfold planeExact at he
    rw [hsq, Nat.sub_self] at he
    exact he
  have hi : Function.Injective (atSites n p D) := (space_empty n p D).mp hZero
  have hs : Function.Surjective (atSites n p D) :=
    space_onto n p D (le_of_eq hsq.symm) he
  exact ⟨LinearEquiv.ofBijective (atSites n p D) ⟨hi,hs⟩,rfl⟩

/-- The signed-positive-part binomial formula of the paper uses the
    strict polynomial-degree cutoff d+1 in the original Hasse map. -/
theorem original_ten_equal_planeExact_binomial
    (p : Fin 10 → K × K) (d m : ℕ)
    (he : planeExact (fun _ : Fin 10 => m) p (d+1)) :
    planeDim (fun _ : Fin 10 => m) p (d+1) =
      (d+2).choose 2-10*(m+1).choose 2 := by
  unfold planeExact at he
  rw [original_plane_tri_eq_binomial,original_ten_equal_jetLength_binomial] at he
  exact he

/-- Chi(D)=0 is literal equality of both binomial lengths. When
    interpolation is exact the displayed evaluation itself is an iso. -/
theorem original_ten_equal_evaluation_iso_of_exact_chi_zero
    (p : Fin 10 → K × K) (d m : ℕ)
    (he : planeExact (fun _ : Fin 10 => m) p (d+1))
    (hχ : (d+2).choose 2 = 10*(m+1).choose 2) :
    ∃ e : Lower K (d+1) ≃ₗ[K] Targets K (fun _ : Fin 10 => m),
      e.toLinearMap=atSites (fun _ : Fin 10 => m) p (d+1) := by
  have hsq : tri (d+1)=jetLength (fun _ : Fin 10 => m) := by
    rw [original_plane_tri_eq_binomial,original_ten_equal_jetLength_binomial]
    exact hχ
  exact actual_atSites_linearEquiv_of_exact_square (fun _ : Fin 10 => m) p (d+1) hsq he

end EPI.CobleOriginalPlaneExactSquareEvaluation
