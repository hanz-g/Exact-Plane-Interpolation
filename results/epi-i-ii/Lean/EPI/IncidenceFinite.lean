import EPI.IncidencePLU
import Mathlib.LinearAlgebra.Matrix.Block

/-! A transparent finite scan for checking the residue matrix without relying on a native evaluator. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

def test (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => test P n && P n

theorem test_ok {P : ℕ → Bool} {n : ℕ} (h : test P n = true) :
    ∀ j, j < n → P j := by
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    rw [test,Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with u|rfl
    · exact ih h.1 j u
    exact h.2

def allFin {n : ℕ} [NeZero n] (P : Fin n → Bool) :=
  test (fun i => P (Fin.ofNat n i)) n

theorem all_ok {n : ℕ} [NeZero n] {P : Fin n → Bool} (h : allFin P = true) (i : Fin n) :
    P i = true := by
  have u := test_ok h i.val i.isLt
  simpa only [Fin.ofNat_val_eq_self] using u

def eqb (x y : k) : Bool := (x.re.val == y.re.val) && (x.im.val == y.im.val)

theorem eqb_ok {x y : k} (h : eqb x y = true) : x = y := by
  rw [eqb,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  exact QuadraticAlgebra.ext (ZMod.val_injective _ h.1) (ZMod.val_injective _ h.2)

def run {n : ℕ} [NeZero n] (f : Fin n → k) : ℕ → k
  | 0 => 0
  | i+1 => run f i + f (Fin.ofNat n i)

def prod {n : ℕ} [NeZero n] (f : Fin n → k) : ℕ → k
  | 0 => 1
  | i+1 => prod f i * f (Fin.ofNat n i)

theorem run_sum {n : ℕ} [NeZero n] (f : Fin n → k) : run f n = ∑ i, f i := by
  have r (j : ℕ) : run f j = ∑ i ∈ range j, f (Fin.ofNat n i) := by
    induction j with
    | zero => simp [run]
    | succ j a => rw [run,a,sum_range_succ]
  rw [r,← Fin.sum_univ_eq_sum_range]
  simp only [Fin.ofNat_val_eq_self]

theorem prod_eq {n : ℕ} [NeZero n] (f : Fin n → k) : prod f n = ∏ i, f i := by
  have r (j : ℕ) : prod f j = ∏ i ∈ range j, f (Fin.ofNat n i) := by
    induction j with
    | zero => simp [prod]
    | succ j a => rw [prod,a,prod_range_succ]
  rw [r,← Fin.prod_univ_eq_prod_range]
  simp only [Fin.ofNat_val_eq_self]

def rowTest (A B C : Matrix Index Index k) (i : Index) :=
  allFin fun j => eqb (run (fun l => A i l * B l j) 33) (C i j)

theorem rowTest_ok {A B C : Matrix Index Index k}
    (h : ∀ i, rowTest A B C i = true) : A*B = C := by
  ext i j : 1
  have u := eqb_ok (all_ok (h i) j)
  rwa [run_sum] at u

end Marked

end
end EPI.Incidence
