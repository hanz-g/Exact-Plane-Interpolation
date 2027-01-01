import EPIEllipticMarkedChartPassage

/-! Complete theta spaces in a common coefficient field. Multiplication and rank hold before projection to any jet quotient. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
open ProductTest MarkedChart
variable (S : Type*) [Field S] [Algebra K S]

def whole (q p c : Kˣ) (d : ℕ) := extendedLine S (germs q p c d)
def flexNet (q p : Kˣ) (d : ℕ) := whole S q p ((-p⁻¹)^d) d

include hq

theorem whole_rank (hd : 0 < d) (p c : Kˣ) :
    finrank S (whole S q p c d) = d := by
  rw [whole,← readTheta_range hq hd, full_rank S _ (readTheta_faithful hq hd (Nat.lt_succ_self d) p c)]
  exact finrank_tateThetaCoefficients q c d hd

theorem whole_product (hd : 0 < d) (he : 0 < e) (a b p : Kˣ) :
    whole S q p a d * whole S q p b e ≤ whole S q p (a*b) (d+e) := by
  rw [whole,whole,← extend_product]
  exact extend_mono S (germ_product hq hd he a b p)

theorem net_product (hd : 0 < d) (he : 0 < e) (p : Kˣ) :
    flexNet S q p d * flexNet S q p e ≤ flexNet S q p (d+e) := by
  unfold flexNet
  rw [pow_add]
  exact whole_product hq S hd he _ _ _

end
end EPI.Elliptic.TateLine
