import EPIEllipticTateLinePlaneEquation

/-! Two orders at a flex and one value away from it determine a line. The two divisions leave the canonical degree-one theta block. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
variable {hq} (r : PlaneCoordinates q hq)
open EPI.Elliptic.MarkedChart


omit [CharZero K] in
theorem residual_value (hd : 0 < d) {g : Space q c d}
    (hu : cl q u ≠ cl q p)
    (w : value hq (by omega) u (times hq hd (by decide) (single q (-p⁻¹)) g) = 0) :
    value hq hd u g = 0 := by
  change value hq _ u (product g (single q (-p⁻¹))) = 0 at w
  rw [value_product hq hd (by decide)] at w
  exact (mul_eq_zero.mp w).resolve_right (mt (block_zero hq _ _).mp hu)

theorem flex_unique (hu : cl q u ≠ cl q p)
    (f : Space q ((-p⁻¹) * (-p⁻¹) * (-p⁻¹)) 3)
    (z : X^2 ∣ readTheta hq p _ (by decide) f)
    (h : value hq (by decide) u f = 0) : f = 0 := by
  obtain ⟨g,lg,k⟩ := lower_jet (hq:=hq) (p:=p) (e:=1) (d:=2) (by decide) f z
  rw [← k] at h ⊢
  have l := residual_value (by decide) hu h
  obtain ⟨j,_,w⟩ := lower_jet (hq:=hq) (p:=p) (e:=0) (d:=1) (by decide) g lg
  rw [← w] at l ⊢
  have v := residual_value (by decide) hu l
  have a := mt (block_zero hq _ _).mp hu
  have t : j = 0 := by
    apply one_injective hq _ u (mt (single_zero hq _ _).mpr a)
    rwa [map_zero]
  rw [t,map_zero,map_zero]

end
end EPI.Elliptic.TateLine
