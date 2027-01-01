import EPIEllipticTateLineCubicProducts

/-! Cubic multiplication and cancellation in the eleven-dimensional jet ring. The line recovered by cancellation may itself be a pencil. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
open ProductTest
variable (S : Type*) [Field S] [Algebra K S]

abbrev shortImage (q p a : Kˣ) (d : ℕ) := slice S 11 (germs q p a d)

include hq

theorem short_cubic (a b p : Kˣ) :
    shortImage S q p a 3 * shortImage S q p b 3 = shortImage S q p (a*b) 6 := by
  unfold shortImage
  rw [slice_product,cubics hq]

theorem short_cancel {W : Submodule S (JetRing S 11)} (l : 2 ≤ d) (r : d ≤ 6)
    (h : shortImage S q p a 2 * W ≤ shortImage S q p (a*b) (d+2)) :
    W ≤ shortImage S q p b d := by
  obtain ⟨x,y,k,g⟩ := slice_unit hq S (r:=11) (by decide) a p
  have m : shortImage S q p a 2 * shortImage S q p b d ≤ shortImage S q p (a*b) (d+2) := by
    unfold shortImage
    rw [slice_product,show d+2 = 2+d by omega]
    exact Submodule.map_mono (extend_mono S (germ_product hq (by decide) (by omega) _ _ _))
  apply cancel m k g (slice_theta hq S (by omega) (by omega) p b)
    (slice_theta hq S (by omega) (by omega) p (a*b)) _ h
  unfold shortImage
  rw [slice_pencil hq S (by omega),slice_theta hq S (by omega) (by omega)]

end
end EPI.Elliptic.TateLine
