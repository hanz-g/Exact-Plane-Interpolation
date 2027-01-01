import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Group.Units.Basic

/-! Signed binomial coefficients for the Laurent exponents in
§13.6, justified in formal power series. The negative case is
the inverse unit series, not a division of a formal polynomial
by a nonunit. All identities hold before reducing to any residue field. -/
noncomputable section
namespace EPI.CobleSignedBinomial
open scoped PowerSeries Polynomial BigOperators
open PowerSeries
set_option autoImplicit false
universe u
variable (R : Type u) [CommRing R]

def signedChoose : ℤ → ℕ → R
  | .ofNat n, k => n.choose k
  | .negSucc d, k => (-1 : R)^k * ((d+k).choose k : R)

private theorem geom_one_mul_one_sub : (PowerSeries.mk 1 : PowerSeries R) * (1-PowerSeries.X)=1 := by
  rw [mul_comm,PowerSeries.ext_iff]
  intro n
  cases n with
  | zero => simp
  | succ n => simp [sub_mul]

private theorem geom_neg_mul_one_add :
    (PowerSeries.mk fun n => (-1 : R)^n) * (1+PowerSeries.X)=1 := by
  have h := congrArg (PowerSeries.rescale (-1 : R)) (geom_one_mul_one_sub R)
  simpa [PowerSeries.rescale_mk,PowerSeries.rescale_neg_one_X,sub_neg_eq_add] using h

def onePlusXUnit : (PowerSeries R)ˣ where
  val := 1+PowerSeries.X
  inv := PowerSeries.mk fun n => (-1 : R)^n
  val_inv := by rw [mul_comm]; exact geom_neg_mul_one_add R
  inv_val := geom_neg_mul_one_add R

private theorem geom_pow_coeff (d : ℕ) :
    (PowerSeries.mk 1 : PowerSeries R)^(d+1) =
      PowerSeries.mk (fun n => ((d+n).choose d : R)) := by
  induction d with
  | zero => ext; simp
  | succ d hd =>
    ext n
    rw [pow_add,hd,pow_one,mul_comm,PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_mk,Pi.one_apply,one_mul]
    norm_cast
    rw [Finset.sum_antidiagonal_choose_add,add_right_comm]

theorem signed_choose_one_plus_X (n : ℤ) (k : ℕ) :
    PowerSeries.coeff k (↑((onePlusXUnit R)^n) : PowerSeries R) = signedChoose R n k := by
  cases n with
  | ofNat n =>
    change PowerSeries.coeff k (↑((onePlusXUnit R)^(n:ℤ)) : PowerSeries R) = (n.choose k : R)
    rw [zpow_natCast,Units.val_pow_eq_pow_val]
    change PowerSeries.coeff k ((1+PowerSeries.X : PowerSeries R)^n)=(n.choose k : R)
    have hp : ((1+PowerSeries.X : PowerSeries R)^n) =
        (((Polynomial.X+Polynomial.C (1:R))^n : R[X]) : PowerSeries R) := by
      rw [Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,
        map_one,add_comm]
    rw [hp,Polynomial.coeff_coe,Polynomial.coeff_X_add_C_pow,one_pow,one_mul]
  | negSucc d =>
    rw [zpow_negSucc,←inv_pow,Units.val_pow_eq_pow_val]
    change PowerSeries.coeff k ((PowerSeries.mk fun n => (-1 : R)^n)^(d+1)) =
      (-1 : R)^k*((d+k).choose k : R)
    have hs : (PowerSeries.rescale (-1 : R)) (PowerSeries.mk 1) =
        (PowerSeries.mk fun n => (-1 : R)^n) := by simp [PowerSeries.rescale_mk]
    rw [←hs,←map_pow,geom_pow_coeff R,PowerSeries.coeff_rescale,PowerSeries.coeff_mk,
      Nat.choose_symm_add]

theorem signed_choose_add_series (m n : ℤ) :
    (↑((onePlusXUnit R)^(m+n)) : PowerSeries R) =
      (↑((onePlusXUnit R)^m) : PowerSeries R)*(↑((onePlusXUnit R)^n) : PowerSeries R) := by
  rw [zpow_add,Units.val_mul]

theorem signed_choose_vandermonde (m n : ℤ) (k : ℕ) :
    signedChoose R (m+n) k =
      ∑ r ∈ Finset.antidiagonal k, signedChoose R m r.1 * signedChoose R n r.2 := by
  rw [←signed_choose_one_plus_X R (m+n) k,signed_choose_add_series R,
    PowerSeries.coeff_mul]
  simp only [signed_choose_one_plus_X]

end EPI.CobleSignedBinomial
