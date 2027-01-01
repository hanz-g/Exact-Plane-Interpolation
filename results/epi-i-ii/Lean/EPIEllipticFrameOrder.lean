import EPIEllipticFloorRows
import Mathlib.RingTheory.PowerSeries.Basic

/-! A filtered change of coordinates on the truncated transverse jets. Normal order k, then transverse degree i. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j t k : ℕ} {m : ℕ → ℤ}

def Stair (n : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, m i ≤ m j + (↑(j-i:ℕ):ℤ)

theorem Gentle.stair (g : Gentle n m) : Stair n m := by
  intro i a j b
  rcases le_total i j with d|d
  · induction j, d using Nat.le_induction with
    | base => simp
    | succ j ij ih =>
      have h := (g (show j ≤ j+1 by omega) b (by omega)).2
      have u := ih (by omega)
      omega
  · suffices m i ≤ m j by omega
    induction i, d using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      exact (g (show i ≤ i+1 by omega) a (by omega)).1.trans (ih (by omega))

def FlatJet (n : ℕ) (m : ℕ → ℤ) (x : ℕ → PowerSeries K) : Prop :=
  ∀ i ≤ n, ∀ k : ℕ, (k:ℤ) < m i → coeff k (x i) = 0

def combineRows (n : ℕ) (M : ℕ → ℕ → PowerSeries K) (x : ℕ → PowerSeries K) (i : ℕ) :=
  ∑ j ∈ range (n+1), M i j * x j

structure Frame (n : ℕ) (M : ℕ → ℕ → PowerSeries K) : Prop where
  cost : ∀ i ≤ n, ∀ j ≤ n, ∀ t : ℕ, i+t < j → coeff t (M i j) = 0
  main : ∀ i ≤ n, constantCoeff (M i i) ≠ 0

theorem Stair.move (s : Stair n m) (a : i ≤ n) (b : j ≤ n)
    (c : (k:ℤ) < m i) {u : ℕ} (v : t+u = k) (w : j ≤ i+t) : (u:ℤ) < m j := by
  have z := s i a j b
  omega

end
end EPI.Elliptic
