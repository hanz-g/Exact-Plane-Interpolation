import EPIEllipticTateLineTaylorRank
import EPIEllipticProductTestWindowProduct
import EPIEllipticProductTestUnitPencil

/-! Two prescribed quadratic theta spaces and the powers of one residual multiplier in the finite local algebra. -/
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
variable (S : Type*) [Field S] [Algebra K S] {r : ℕ}

include hq

theorem slice_theta (hd : 0 < d) (lt : d < r) (p c : Kˣ) :
    finrank S (slice S r (germs q p c d)) = d := by
  rw [← readTheta_range hq hd p c, slice_rank S _ (readTheta_faithful hq hd lt p c)]
  exact finrank_tateThetaCoefficients q c d hd

theorem slice_pencil (hd : 3 ≤ d) (a b p : Kˣ) :
    slice S r (germs q p a 2) * slice S r (germs q p b d) =
      slice S r (germs q p (a*b) (d+2)) := by
  rw [slice_product,mul_comm (germs _ _ _ _),pencil hq hd,_root_.mul_comm a b]

theorem slice_unit (h : 2 < r) (a p : Kˣ) :
    ∃ x y, slice S r (germs q p a 2) = Submodule.span S {x,y} ∧ IsUnit x := by
  let _ := infinite_point hq
  obtain ⟨f,g⟩ := nonvanishing hq a p (d:=2) le_rfl
  have u : IsUnit (taylor 2 p f.val) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,constant_taylor hq (by decide)]
    exact isUnit_iff_ne_zero.mpr g
  let x := PowerSeries.map (algebraMap K S) (taylor 2 p f.val)
  have k : x ∈ extendedLine S (germs q p a 2) :=
    Submodule.subset_span ⟨_,mem_germs hq (by decide) f p,rfl⟩
  exact unit_pencil (slice_theta hq S (by decide) h p a)
    (a:=project S r x) ⟨x,k,rfl⟩ ((u.map (PowerSeries.map (algebraMap K S))).map (project S r))

end
end EPI.Elliptic.TateLine
