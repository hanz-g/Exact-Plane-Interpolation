import EPIEllipticTateLineExtendedPencil

/-! An arbitrary line with coefficients in the comparison field lies in the complete net. Incidence with the chosen point cuts out its genuine theta factor. -/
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


variable {S} (p u : Kˣ) (a b c : S)

def PlaneCoordinates.line : Rₛ :=
  a • overGerm S hq (by decide) p r.z +
  b • overGerm S hq (by decide) p r.x +
  c • overGerm S hq (by decide) p r.y

def PlaneCoordinates.evaluate : S :=
  a * atValue S hq (by decide) u r.z +
  b * atValue S hq (by decide) u r.x +
  c * atValue S hq (by decide) u r.y

theorem PlaneCoordinates.line_mem : r.line p a b c ∈ whole S q p (-1) 3 := by
  let U := whole S q p (-1) 3
  exact U.add_mem (U.add_mem (U.smul_mem a (over_mem S _ p r.z))
    (U.smul_mem b (over_mem S _ p r.x))) (U.smul_mem c (over_mem S _ p r.y))

theorem PlaneCoordinates.point_line (h : r.evaluate u a b c = 0) :
    ∃ y ∈ whole S q p ((-1) / (-u⁻¹)) 2,
      r.line p a b c = overGerm S hq (by decide) p (single q (-u⁻¹))*y := by
  obtain ⟨t,v⟩ := residual_generator (hq:=hq) S (by decide : 0 < 2) u p (-1)
  obtain ⟨z,hz,wz⟩ := v r.z
  obtain ⟨x,hx,wx⟩ := v r.x
  obtain ⟨y,hy,wy⟩ := v r.y
  let U := whole S q p ((-1) / (-u⁻¹)) 2
  refine ⟨a • z + b • x + c • y,
    U.add_mem (U.add_mem (U.smul_mem a hz) (U.smul_mem b hx)) (U.smul_mem c hy),?_⟩
  have k := congrArg (fun s : S => s • t) h
  dsimp only [evaluate] at k
  rw [zero_smul] at k
  rw [line,wz,wx,wy]
  simp only [PowerSeries.smul_eq_C_mul,map_add,map_mul] at k ⊢
  linear_combination k

end
end EPI.Elliptic.TateLine
