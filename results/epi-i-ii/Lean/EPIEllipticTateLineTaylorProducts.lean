import EPIEllipticTateLineMomentsConvolution

/-! Multiplicativity of the Taylor expansion as a power series, together with the exact additive laws. -/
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

variable [CharZero K] {s : ℤ}

open Finset


include hq in
theorem taylor_product (hd : 0 < d) (he : 0 < e) (f : Space q b d) (g : Space q c e)
    (p : Kˣ) (s : ℤ) :
    taylor s p (product f g).val = taylor s p f.val * taylor s p g.val := by
  apply PowerSeries.ext
  intro k
  rw [coeff_mul]
  have t := hasSum_sum (s:=antidiagonal k) fun a _ =>
    hasSum_tsum_bilinear_sub_of_nonarchimedean (R:=K) mult_bound
      (moment_sum (hq:=hq) hd f p s a.1) (moment_sum (hq:=hq) he g p s a.2)
  refine (moment_sum (hq:=hq) (by omega) (product f g) p s k).unique (t.congr_fun ?_)
  intro j
  exact moment_convolution (hq:=hq) hd he f g p s j k

include hq in
theorem taylor_add (hd : 0 < d) (f g : Space q c d) (p : Kˣ) (s : ℤ) :
    taylor s p (f+g).val = taylor s p f.val + taylor s p g.val := by
  apply PowerSeries.ext
  intro k
  rw [map_add]
  refine (moment_sum (hq:=hq) hd (f+g) p s k).unique
    (((moment_sum (hq:=hq) hd f p s k).add (moment_sum (hq:=hq) hd g p s k)).congr_fun ?_)
  intro j
  simp [moment,add_mul,mul_add]

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem taylor_neg (A : ℤ → K) (p : Kˣ) (s : ℤ) :
    taylor s p (-A) = -taylor s p A := by
  ext k
  simp [moment,taylor,tsum_neg]

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem taylor_zero (p : Kˣ) (s : ℤ) : taylor s p (0 : ℤ → K) = 0 := by
  ext k
  simp [moment,taylor]

end
end EPI.Elliptic.TateLine
