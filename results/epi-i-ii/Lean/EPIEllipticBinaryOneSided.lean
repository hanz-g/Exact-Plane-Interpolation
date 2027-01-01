import EPIEllipticTaylorCriterion

/-! Only one implication of frame invariance is needed for upper bounds. The other column may be arbitrary, even singular. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Finset
variable {K : Type*} [Field K] {n : ℕ} {l : ℕ → ℤ}
local notation "B₁" => PowerSeries (PowerSeries K)
variable {B V H : PowerSeries (PowerSeries K)} {δ : PowerSeries K} {b : ℕ → PowerSeries K}


theorem one_sided (s : Stair n l) (o : constantCoeff (constantCoeff B) = 0)
    (f : FlatJet n l b) (V : B₁) :
    FlatJet (K:=K) n l (fun i => coeff i
      (∑ j ∈ range (n+1), V^(n-j) * B^j * C (b j))) := by
  intro i hi k hk
  simp only [map_sum]
  refine sum_eq_zero fun j hj => ?_
  have p := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [coeff_mul_C,coeff_mul]
  refine sum_eq_zero ?_
  rintro ⟨t,u⟩ ht
  have a : t+u = k := mem_antidiagonal.mp ht
  change coeff t (chartEntry (V^(n-j)) B i j) * coeff u (b j) = 0
  by_cases w : j ≤ i+t
  · rw [f j p u (s.move hi p hk a w),mul_zero]
  have e : X^1 ∣ constantCoeff B := by rw [pow_one,X_dvd_iff,o]
  rw [weighted_cost (p:=1) e (by omega),zero_mul]

end
end EPI.Elliptic.Binary
