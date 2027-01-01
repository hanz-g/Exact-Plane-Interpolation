import EPIEllipticTateLinePencil

/-! A simple theta zero lowers the required jet by one. Recording the quotient as a linear map avoids reindexing identities on raw coefficients. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise

include hq

theorem lower_jet (hd : 0 < d) (f : Space q (c * -p⁻¹) (d+1))
    (z : X^(e+1) ∣ taylor 2 p f.val) :
    ∃ g : Space q c d, X^e ∣ taylor 2 p g.val ∧
      times hq hd (by decide) (single q (-p⁻¹)) g = f := by
  have h : value hq (by omega) p f = 0 := by
    rw [← constant_taylor _ _ _ _ 2,← X_dvd_iff]
    exact (dvd_pow_self _ (by omega)).trans z
  obtain ⟨g,t,_⟩ := (divide hq hd c p f).mp h
  refine ⟨g,?_,t⟩
  have r := theta_parameter hq p (by decide : (2 : ℤ) ≠ 0)
  have u : taylor 2 p (single q (-p⁻¹)).val ≠ 0 := by
    intro k
    rw [k,zero_dvd_iff] at r
    exact X_ne_zero r
  rw [← t,taylor_product (hq:=hq) hd (by decide),mul_comm] at z
  exact drop_power u r z

omit [CharZero K] in
theorem one_injective (c p : Kˣ) (v : cl q c ≠ cl q (-p⁻¹)) :
    Function.Injective (value (c:=c) (d:=1) hq (by decide) p) := by
  have w := mt (single_zero hq c p).mp v
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_tateThetaCoefficients q c 1 (by decide)).trans (finrank_self K).symm)).mpr
  intro x
  exact ⟨(x / value hq (by decide) p (single q c)) • single q c,
    by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ w]⟩

end
end EPI.Elliptic.TateLine
