import BiranIIDifferential

/-! An actual arc in a chart, produced by integrating a derivation
    purely formally, coefficient by coefficient. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

theorem factorial_cast_ne (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem split_factorials (r i : ℕ) (h : i ≤ r) (x y : K) :
    (r.choose i : K) * (x*y) / r.factorial =
      (x / i.factorial) * (y / (r-i).factorial) := by
  rw [div_mul_div_comm]
  have e : (r.choose i : K) * i.factorial * (r-i).factorial = r.factorial := by
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial h]
  apply (div_eq_div_iff (factorial_cast_ne K r)
      (mul_ne_zero (factorial_cast_ne K i) (factorial_cast_ne K (r-i)))).mpr
  rw [← e]
  ring

variable (p : A →ₐ[K] K) (D : Module.End K A)

omit [CharZero K] in
theorem derivation_constant (h : derivationRule D) (c : K) :
    D (algebraMap K A c) = 0 := by
  have e := h 1 1
  simp only [mul_one,one_mul] at e
  have e' : D 1 = 0 := by
    exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [add_zero];exact e.symm)
  rw [Algebra.algebraMap_eq_smul_one,map_smul,e',smul_zero]

def expSeries (a : A) : PowerSeries K :=
  PowerSeries.mk (fun r => p ((D^r) a) / r.factorial)

omit [CharZero K] in
theorem expSeries_constant (h : derivationRule D) (c : K) :
    expSeries p D (algebraMap K A c) = PowerSeries.C c := by
  ext n
  cases n with
  | zero => simp [expSeries]
  | succ n => simp [expSeries,pow_succ,derivation_constant D h]

theorem expSeries_mul (h : derivationRule D) (a b : A) :
    expSeries p D (a*b) = expSeries p D a * expSeries p D b := by
  ext r
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold expSeries
  simp only [PowerSeries.coeff_mk,iterated_rule D h,map_sum,map_mul,nsmul_eq_mul,map_natCast]
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← div_eq_mul_inv]
  exact split_factorials r i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _ _

def expArc (h : derivationRule D) : A →ₐ[K] PowerSeries K where
  toFun := expSeries p D
  map_one' := by simpa using expSeries_constant p D h 1
  map_zero' := by simpa using expSeries_constant p D h 0
  map_add' := by intro a b; ext r; simp [expSeries,add_div]
  map_mul' := expSeries_mul p D h
  commutes' := expSeries_constant p D h

theorem exp_coeff (h : derivationRule D) (a : A) (r : ℕ) :
    PowerSeries.coeff r (expArc p D h a) = p ((D^r) a) / r.factorial :=
  PowerSeries.coeff_mk r (fun s => p ((D^s) a) / s.factorial)
end
end BiranII
