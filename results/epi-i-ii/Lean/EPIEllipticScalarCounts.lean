import EPIEllipticScalarJetRanks

/-! Pair the scalar rows after reversing the quotient order. The elementary modification contributes exactly n(n+1)/2 linear conditions. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}

open EPI.Incidence.Coble.TwoWeights
variable {u : ℕ → ℕ} {t c b : PowerSeries K}

open PowerSeries LinearMap
variable {V : Type*} [AddCommGroup V] [Module K V]

open Finset
variable {l r : ℕ → ℤ} {x h : ℤ}


def weights (n : ℕ) (l : ℕ → ℤ) (i : ℕ) := (l (n-i)).toNat

theorem length_eq (p : ∀ i ≤ n, 0 ≤ l i) (i : ℕ) :
    lengths n (weights n l) i = (↑(n-i):ℤ) + l (n-i) := by
  rw [lengths,weights,Nat.cast_add,Int.toNat_of_nonneg (p _ (Nat.sub_le _ _))]

theorem paired_weights (b : Balanced n h l) (i : ℕ) (v : i ≤ n) :
    pairRows n (lengths n (weights n l)) i = (n:ℤ)+h := by
  have p := fun i h => (b.positive i h).le
  rw [pairRows,length_eq p,length_eq p,Nat.sub_sub_self v]
  have := b.comp i v
  omega

theorem square_count (b : Balanced n ((n:ℤ)-2*x) l) :
    amount n (lengths n (weights n l)) = (n+1:ℤ)*(n-x) := by
  have g := sum_rows (paired_weights b)
  rw [paired] at g
  linarith

theorem cost (p : ∀ i ≤ n, 0 ≤ l i) :
    amount n (lengths n (weights n l)) = amount n (fun i => ↑(n-i)) + amount n l := by
  have z := sum_range_reflect l (n+1)
  rw [Nat.add_sub_cancel] at z
  simp only [amount,length_eq p,sum_add_distrib,z]

end
end EPI.Elliptic.Scalar
