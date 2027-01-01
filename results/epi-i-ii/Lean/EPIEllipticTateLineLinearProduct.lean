import EPIEllipticTateLineProducts

/-! Multiplication by a fixed section acts linearly on the coefficient spaces. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K]


include hq in
omit [IsUltrametricDist K] in
theorem coeff_sum (hd : 0 < d) (f : Space q b d) : Summable f.val := by
  simpa using summable_tateThetaCoefficients q b hq hd f 1

include hq in
theorem slice_sum (hd : 0 < d) (he : 0 < e) (f : Space q b d) (g : Space q c e) (i : ℤ) :
    Summable (fun j => f.val j * g.val (i-j)) := by
  have r := summable_bilinear_of_nonarchimedean (fun x y : K => x*y)
    (C:=1) (fun x y => by simp) (coeff_sum hq hd f) (coeff_sum hq he g)
  exact r.comp_injective (show Function.Injective (fun j : ℤ => (j,i-j)) from
    fun _ _ h => (Prod.mk.inj h).1)

def times (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (he : 0 < e) (g : Space q c e) :
    Space q b d →ₗ[K] Space q (b*c) (d+e) where
  toFun f := product f g
  map_add' f f' := by
    apply Subtype.ext
    funext i
    simp only [product_apply,Submodule.coe_add,Pi.add_apply,add_mul]
    exact (slice_sum hq hd he f g i).tsum_add (slice_sum hq hd he f' g i)
  map_smul' x f := by
    apply Subtype.ext
    funext i
    simp only [product_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_assoc,tsum_mul_left]

end
end EPI.Elliptic.TateLine
