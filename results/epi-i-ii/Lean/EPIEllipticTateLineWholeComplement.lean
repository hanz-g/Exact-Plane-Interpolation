import EPIEllipticTateLineWhole

/-! Every line of degree from two to four embeds in the degree-six system by a multiplier which is a unit at the mark. -/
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

include hq

theorem whole_unit (hd : 2 ≤ d) (p c : Kˣ) :
    ∃ f ∈ whole S q p c d, IsUnit f := by
  let _ := infinite_point hq
  obtain ⟨f,g⟩ := nonvanishing hq c p hd
  have u : IsUnit (taylor 2 p f.val) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,constant_taylor hq (by omega)]
    exact isUnit_iff_ne_zero.mpr g
  exact ⟨_,Submodule.subset_span ⟨_,mem_germs hq (by omega) f p,rfl⟩,u.map (PowerSeries.map (algebraMap K S))⟩

theorem whole_complement (hd : 2 ≤ d) (l : d ≤ 4) (p c : Kˣ) :
    Complement (whole S q p c d) (flexNet S q p 6) := by
  obtain ⟨f,g,h⟩ := whole_unit hq S (d:=6-d) (by omega) p ((-p⁻¹)^6 / c)
  refine ⟨f,h,fun b hb => ?_⟩
  have y := whole_product hq S (d:=6-d) (e:=d) (by omega) (by omega) ((-p⁻¹)^6 / c) c p
    (Submodule.mul_mem_mul g hb)
  rw [div_mul_cancel,Nat.sub_add_cancel (by omega : d ≤ 6)] at y
  exact y

end
end EPI.Elliptic.TateLine
