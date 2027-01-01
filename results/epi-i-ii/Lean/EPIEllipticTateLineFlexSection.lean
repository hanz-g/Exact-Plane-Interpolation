import EPIEllipticTateLineWholeComplement

/-! The distinguished degree-one block is a local parameter. Its cube is the flex coordinate of the degree-three net. -/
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

theorem simple_section (p : Kˣ) :
    ∃ x ∈ flexNet S q p 1, AtOrder 1 x := by
  let f := single q (-p⁻¹)
  let g := taylor 2 p f.val
  let m := PowerSeries.map (algebraMap K S)
  have v : g ∣ X := theta_parameter hq p (by decide)
  have w : X ∣ g := by
    rw [X_dvd_iff]
    exact (constant_taylor hq (by decide) f p 2).trans ((block_zero hq p p).mpr rfl)
  have a : m g ∣ X := by simpa [m] using map_dvd m v
  have b : X ∣ m g := by simpa [m] using map_dvd m w
  refine ⟨m g,?_,order_of_dvd (by rwa [pow_one]) (fun j => ?_)⟩
  · rw [flexNet,pow_one]
    exact Submodule.subset_span ⟨_,mem_germs hq (by decide) f p,rfl⟩
  have h := X_pow_dvd_iff.mp (j.trans a) 1 (by decide)
  simp at h

end
end EPI.Elliptic.TateLine
