import EPI.CapRow

/-! Telescope the ranges of consecutive blocks. Pay the remaining at most three singletons from the last row. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
open EPI.Quartet.Asymptotic
namespace Cap

theorem consecutive {b : ℕ} (p t : Fin b → ℝ) (M m : ℝ) (e : m ≤ M)
    (hi : ∀ i, p i ≤ M) (lo : ∀ i, m ≤ t i)
    (g : ∀ i j, i < j → p j ≤ t i) : ∑ i, (p i - t i) ≤ M - m := by
  induction b generalizing M with
  | zero => simpa using sub_nonneg.mpr e
  | succ b ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun i => p i.succ) (fun i => t i.succ) (t 0)
      (lo _) (fun i => g _ _ (Fin.succ_pos _)) (fun i => lo _)
      (fun i j h => g _ _ (Fin.succ_lt_succ_iff.mpr h))
    exact (add_le_add (sub_le_sub_left (le_refl (t 0)) (p 0)) h).trans (by linarith [hi 0])

variable {J : Type*} [Fintype J] {b : ℕ} {x : Input J (Fin b)}

structure Sorted (x : Input J (Fin b)) : Prop where
  withinRows : OrderedRows x
  between : ∀ i j, i < j → row x j 0 ≤ row x i 3
  tail : ∀ i j, x (.inl j) ≤ row x i 3

theorem telescoping (e : Sorted x) (r : Fintype.card J ≤ 3)
    {M m : ℝ} (hm : 0 ≤ m) (a : m ≤ M) (hi : ∀ i, row x i 0 ≤ M)
    (lo : ∀ i, m ≤ row x i 3) (t : ∀ j, x (.inl j) ≤ m) : cost (transform x) ≤ 3*M := by
  have y := consecutive (fun i => row x i 0) (fun i => row x i 3) M m a hi lo e.between
  have s : (∑ j, x (.inl j)) ≤ 3*m := by
    calc
      _ ≤ ∑ _ : J, m := Finset.sum_le_sum fun j _ => t j
      _ = (Fintype.card J : ℝ) * m := by simp
      _ ≤ 3*m := mul_le_mul_of_nonneg_right (by exact_mod_cast r) hm
  have z : 2 * (∑ i, spread (transform x) i) ≤ 3 * ∑ i, (row x i 0 - row x i 3) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (row_bounds e.withinRows i).1
  change 2 * (∑ i, spread (transform x) i) + (∑ j, x (.inl j)) ≤ 3*M
  linarith

end Cap

end
end EPI.Quartet.Asymptotic
