import EPIEllipticTateLineLiftedJets
import EPIEllipticTaylorSum

/-! Taylor expansion at a multiplicative point via z = p exp(sX). The Taylor coefficients converge for every integral speed, without restricting the residue characteristic. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries
local notation "P₀" => PowerSeries K

variable [CharZero K] {s : ℤ}

open Finset


def moment (s : ℤ) (p : Kˣ) (A : ℤ → K) (k : ℕ) (j : ℤ) : K :=
  coeff k (waveExp K (s*j)) * (A j * ↑(p^j))

def taylor (s : ℤ) (p : Kˣ) (A : ℤ → K) : P₀ :=
  PowerSeries.mk fun k => ∑' j, moment s p A k j

include hq in
theorem moment_sum (hd : 0 < d) (f : Space q c d) (p : Kˣ) (s : ℤ) (k : ℕ) :
    HasSum (moment s p f.val k) (coeff k (taylor s p f.val)) := by
  have h := summable_mul_of_norm_le_one (c:=fun j => ((s*j : ℤ):K)^k)
    (series hq hd f p).summable (fun j => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _))
  rw [taylor,coeff_mk]
  apply Summable.hasSum
  refine (h.div_const (k.factorial : K)).congr ?_
  intro j
  rw [moment,waveCoeff,div_mul_eq_mul_div]

omit [IsUltrametricDist K] in
theorem constant_taylor (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (f : Space q c d)
    (p : Kˣ) (s : ℤ) :
    constantCoeff (taylor s p f.val) = value hq hd p f := by
  rw [← coeff_zero_eq_constantCoeff_apply,taylor,coeff_mk]
  apply HasSum.tsum_eq
  refine (series hq hd f p).congr_fun ?_
  intro j
  rw [moment,coeff_zero_eq_constantCoeff_apply,waveStart,one_mul]

end
end EPI.Elliptic.TateLine
