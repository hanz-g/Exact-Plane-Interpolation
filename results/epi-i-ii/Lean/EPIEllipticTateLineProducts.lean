import EPIEllipticTateLineEvaluation

/-! Quasi-periodic coefficient sequences multiply by convolution, with equality at every nonzero argument. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K]


def product (f : Space q b d) (g : Space q c e) : Space q (b*c) (d+e) :=
  ⟨_,tsum_mul_sub_mem_tateThetaCoefficients f.property g.property⟩

omit [CompleteSpace K] in
theorem product_apply (f : Space q b d) (g : Space q c e) (i : ℤ) :
    (product f g).val i = ∑' j, f.val j * g.val (i-j) := rfl

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem mult_bound (x y : K) :
    ‖LinearMap.mul K K x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by simp

theorem value_product (hd : 0 < d) (he : 0 < e) (f : Space q b d) (g : Space q c e) (u : Kˣ) :
    value hq (by omega) u (product f g) = value hq hd u f * value hq he u g := by
  have z := hasSum_tsum_bilinear_sub_of_nonarchimedean (R:=K)
    mult_bound (series hq hd f u) (series hq he g u)
  refine (series hq _ _ _).unique (z.congr_fun ?_)
  intro i
  rw [product_apply,← tsum_mul_right]
  apply tsum_congr
  intro j
  symm
  change (f.val j * ↑(u^j)) * (g.val (i-j) * ↑(u^(i-j))) =
    f.val j * g.val (i-j) * ↑(u^i)
  rw [show u^i = u^j * u^(i-j) from by rw [← zpow_add];congr 1;omega,Units.val_mul]
  ring

end
end EPI.Elliptic.TateLine
