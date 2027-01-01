import EPIEllipticLocalCoordinate

/-! One triangular lemma covers the ordinary and third-order directions. The unit factor may depend on the column. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j p : ℕ} {m : ℕ → ℤ}
    {g v : PowerSeries (PowerSeries K)}

def Steps (p n : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, m i ≤ m j + (p:ℤ)*(↑(j-i:ℕ):ℤ)

def weightedEntry (v : ℕ → PowerSeries (PowerSeries K))
    (g : PowerSeries (PowerSeries K)) (i j : ℕ) := chartEntry (v j) g i j

theorem Steps.action {v : ℕ → PowerSeries (PowerSeries K)} (l : Steps p n m)
    (d : 0 < p) (b : PowerSeries.X ^ p ∣ constantCoeff g)
    (a : constantCoeff (coeff 1 g) ≠ 0) (e : ∀ j ≤ n, constantCoeff (constantCoeff (v j)) ≠ 0) :
    RowAction n m (weightedEntry v g) where
  move i y j z t h := by
    have c : p*j ≤ p*i+t := le_of_not_gt (fun r => h (weighted_cost b r))
    have r := l i y j z
    rcases le_or_gt j i with w|w
    · rw [Nat.sub_eq_zero_of_le w] at r
      simp only [Nat.cast_zero,mul_zero,add_zero] at r
      exact ⟨.inl w,by omega⟩
    have a : p*(j-i) ≤ t := by rw [Nat.mul_sub]; omega
    have ht := mul_pos d (Nat.sub_pos_of_lt w)
    rw [← Nat.cast_mul] at r
    exact ⟨.inr (ht.trans_le a), by omega⟩
  main i y := by
    have o := PowerSeries.X_dvd_iff.mp ((dvd_pow_self _ d.ne').trans b)
    have h : LocalChange (v i) g := ⟨o,a,e i y⟩
    rw [weightedEntry,h.diagonal]
    exact mul_ne_zero (e i y) (pow_ne_zero _ a)

end
end EPI.Elliptic
