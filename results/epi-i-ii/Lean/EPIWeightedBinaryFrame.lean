import EPIWeightedFiberCoordinate

/-! Polynomial change of basis. The determinant is a unit and the first line is fixed on pP. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j p : ℕ} {m : ℕ → ℤ}
    {a b c d : PowerSeries K}

def binaryLine (a b : PowerSeries K) : PowerSeries (PowerSeries K) :=
  PowerSeries.X * PowerSeries.C a + PowerSeries.C b

def changeBinary (n : ℕ) (a b c d : PowerSeries K) (x : ℕ → PowerSeries K) :=
  ∑ j ∈ range (n+1), binaryLine c d ^ (n-j) * binaryLine a b ^ j * PowerSeries.C (x j)

theorem binary_coeff (n : ℕ) (a b c d : PowerSeries K) (x : ℕ → PowerSeries K) :
    (fun i => coeff i (changeBinary n a b c d x)) =
      combineRows n (weightedEntry (fun j => binaryLine c d ^ (n-j)) (binaryLine a b)) x := by
  funext i
  simp only [changeBinary,combineRows,weightedEntry,chartEntry,map_sum,coeff_mul_C]

theorem Steps.change (m0 : Steps p n m) (t : 0 < p)
    (h : IsUnit (a*d-b*c)) (q : PowerSeries.X^p ∣ b) (x : ℕ → PowerSeries K) :
    FlatJet n m (fun i => coeff i (changeBinary n a b c d x)) ↔ FlatJet n m x := by
  have u := PowerSeries.X_dvd_iff.mp ((dvd_pow_self _ t.ne').trans q)
  have h := h.map (PowerSeries.constantCoeff (R:=K))
  rw [map_sub,map_mul,map_mul,u,zero_mul,sub_zero,
    isUnit_iff_ne_zero] at h
  rw [binary_coeff]
  apply RowAction.invariant
  apply m0.action t
  · simpa [binaryLine] using q
  · simpa [binaryLine] using left_ne_zero_of_mul h
  intro i _
  simpa [binaryLine] using pow_ne_zero (n-i) (right_ne_zero_of_mul h)

end
end EPI.Elliptic
