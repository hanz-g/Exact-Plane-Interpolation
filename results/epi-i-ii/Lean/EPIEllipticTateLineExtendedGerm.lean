import EPIEllipticTateLinePlaneComplete

/-! Scalar extension of the full germ and the evaluation functional, with their common coefficient field made explicit. -/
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
variable (S : Type*) [Field S] [Algebra K S]
local notation "Rₛ" => PowerSeries S


def overGerm (hq : ‖(q:K)‖ < 1) (hd : 0 < d) (p : Kˣ) (f : Space q c d) : Rₛ :=
  PowerSeries.map (algebraMap K S) (readTheta hq p c hd f)

def atValue (hq : ‖(q:K)‖ < 1) (hd : 0 < d) (u : Kˣ) (f : Space q c d) : S :=
  algebraMap K S (value hq hd u f)

theorem over_mem (hd : 0 < d) (p : Kˣ) (f : Space q c d) :
    overGerm S hq hd p f ∈ whole S q p c d :=
  Submodule.subset_span ⟨_,mem_germs hq hd f p,rfl⟩

theorem over_constant (hd : 0 < d) (p : Kˣ) (f : Space q c d) :
    constantCoeff (overGerm S hq hd p f) = atValue S hq hd p f := by
  rw [overGerm,constantCoeff_map]
  exact congrArg (algebraMap K S) (constant_taylor hq hd f p 2)

theorem over_mul (hd : 0 < d) (he : 0 < e) (p : Kˣ)
    (f : Space q b d) (g : Space q c e) :
    overGerm S hq (by omega) p (product f g) = overGerm S hq hd p f * overGerm S hq he p g := by
  unfold overGerm
  rw [← map_mul]
  exact congrArg _ (taylor_product (hq:=hq) hd he f g p 2)

theorem over_smul (hd : 0 < d) (p : Kˣ) (a : K) (f : Space q c d) :
    overGerm S hq hd p (a • f) = algebraMap K S a • overGerm S hq hd p f := by
  rw [overGerm,_root_.map_smul,PowerSeries.smul_eq_C_mul,map_mul,map_C,overGerm,
    PowerSeries.smul_eq_C_mul]

end
end EPI.Elliptic.TateLine
