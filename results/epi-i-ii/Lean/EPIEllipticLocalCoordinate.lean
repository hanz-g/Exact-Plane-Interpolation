import EPIEllipticFrameCriterion

/-! In a local frame v, substituting a centered transverse parameter g costs at least one base power per lost degree. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j t k : ℕ} {m : ℕ → ℤ}

variable {g v : PowerSeries (PowerSeries K)}

structure LocalChange (v g : PowerSeries (PowerSeries K)) : Prop where
  origin : constantCoeff (constantCoeff g) = 0
  tangent : constantCoeff (coeff 1 g) ≠ 0
  unit : constantCoeff (constantCoeff v) ≠ 0

def chartEntry (v g : PowerSeries (PowerSeries K)) (i j : ℕ) := coeff i (v*g^j)

theorem weighted_cost {p : ℕ} (h : PowerSeries.X ^ p ∣ constantCoeff g)
    (w : p*i+t < p*j) :
    coeff t (chartEntry v g i j) = 0 := by
  unfold chartEntry
  induction j generalizing i t with
  | zero => omega
  | succ j ih =>
    rw [pow_succ,← mul_assoc,coeff_mul,map_sum]
    apply sum_eq_zero
    rintro ⟨a,b⟩ f0
    have u : a+b=i := mem_antidiagonal.mp f0
    rw [coeff_mul]
    apply sum_eq_zero
    rintro ⟨c,d⟩ q
    have r : c+d=t := mem_antidiagonal.mp q
    change coeff c (coeff a (v*g^j)) * coeff d (coeff b g) = 0
    by_cases l : p*a+c < p*j
    · rw [ih l,zero_mul]
    rw [Nat.mul_succ] at w
    by_cases y : b = 0
    · have z : d < p := by rw [show i = a by omega] at w; omega
      rw [y,coeff_zero_eq_constantCoeff,PowerSeries.X_pow_dvd_iff.mp h d z,mul_zero]
    have k := Nat.mul_le_mul_left p (show a+1 ≤ i by omega)
    rw [Nat.mul_succ] at k
    omega

theorem LocalChange.cost (h : LocalChange v g) (w : i+t < j) :
    coeff t (chartEntry v g i j) = 0 :=
  weighted_cost (p:=1) (by rw [pow_one,PowerSeries.X_dvd_iff,h.origin]) (by simpa using w)

theorem LocalChange.diagonal (h : LocalChange v g) (i : ℕ) :
    constantCoeff (chartEntry v g i i) =
      constantCoeff (constantCoeff v) * constantCoeff (coeff 1 g)^i := by
  induction i with
  | zero => simp [chartEntry,coeff_zero_eq_constantCoeff]
  | succ i ih =>
    unfold chartEntry at *
    rw [pow_succ,← mul_assoc,coeff_mul,map_sum,
      sum_eq_single_of_mem (i,1) (mem_antidiagonal.mpr rfl),map_mul,ih,pow_succ,mul_assoc]
    rintro ⟨a,b⟩ p q
    have r : a+b=i+1 := mem_antidiagonal.mp p
    change constantCoeff (coeff a (v*g^i) * coeff b g) = 0
    rw [map_mul]
    by_cases e : a < i
    · have z := h.cost (t:=0) (i:=a) (j:=i) (by omega)
      rw [coeff_zero_eq_constantCoeff] at z
      exact mul_eq_zero_of_left z _
    have t : b = 0 := by simp only [ne_eq, Prod.mk.injEq] at q; omega
    rw [t,coeff_zero_eq_constantCoeff,h.origin,mul_zero]

end
end EPI.Elliptic
