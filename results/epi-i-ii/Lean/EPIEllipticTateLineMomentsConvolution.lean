import EPIEllipticTateLineMoments

/-! The finite convolution in the Taylor index and the infinite convolution in the Laurent index commute. -/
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



omit [CharZero K] in
private theorem diagonal {A B : ℤ → K} (ha : Summable A) (hb : Summable B) (j : ℤ) :
    Summable (fun m => A m * B (j-m)) := by
  have r := summable_bilinear_of_nonarchimedean (fun x y : K => x*y)
    (C:=1) (fun x y => by simp) ha hb
  exact r.comp_injective (show Function.Injective (fun m : ℤ => (m,j-m)) from
    fun _ _ h => (Prod.mk.inj h).1)

include hq in
theorem moment_slice (hd : 0 < d) (he : 0 < e) (f : Space q b d) (g : Space q c e)
    (p : Kˣ) (s : ℤ) (j : ℤ) (k : ℕ × ℕ) :
    Summable (fun m => moment s p f.val k.1 m * moment s p g.val k.2 (j-m)) := by
  exact diagonal (moment_sum (hq:=hq) hd f p s k.1).summable
    (moment_sum (hq:=hq) he g p s k.2).summable j

include hq in
theorem moment_convolution (hd : 0 < d) (he : 0 < e) (f : Space q b d) (g : Space q c e)
    (p : Kˣ) (s : ℤ) (j : ℤ) (k : ℕ) :
    moment s p (product f g).val k j =
      ∑ a ∈ antidiagonal k, ∑' m, moment s p f.val a.1 m * moment s p g.val a.2 (j-m) := by
  rw [← Summable.tsum_finsetSum (s:=antidiagonal k)
    (fun a _ => moment_slice (hq:=hq) hd he f g p s j a)]
  unfold moment
  rw [product_apply,← tsum_mul_right,← tsum_mul_left]
  apply tsum_congr
  intro m
  have x : waveExp K (s*j) = waveExp K (s*m) * waveExp K (s*(j-m)) := by
    rw [waveAdd,show s*m+s*(j-m)=s*j by ring]
  rw [x,coeff_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show p^j = p^m * p^(j-m) by rw [← zpow_add];congr 1;omega,Units.val_mul]
  ring

end
end EPI.Elliptic.TateLine
