import EPIEllipticMarkedCubicSquareLift

/-! Two affine coordinates on the normalized model determine a unit label by the rational nodal parameter. A point at infinity gives the identity label. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
local notation "L" => LaurentSeries K
variable {q p : (LaurentSeries K)ˣ} {x y : LaurentSeries K} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S] (g : Axes S)

def ReducedPoint (a : K) (r t : S) : Prop :=
  ∃ x y : L, (tateCurveAt q hq).toAffine.Equation x y ∧
    1 ≤ ‖x‖ ∧ ‖y/(x+y) - includePS K (C a)‖ < 1 ∧
    g.first 1 r = algebraMap L S x ∧ g.second 1 r t = algebraMap L S y

def ReducedMark (a : K) (m : Mark S) : Prop :=
  match m with
  | none => a = 1
  | some (r,t) => ReducedPoint hq g a r t

theorem point_read {a : K} {r t : S} (h : ReducedPoint hq g a r t) :
    ∃ w : PSˣ, constantCoeff w.val = a ∧ point w ∉ Subgroup.zpowers q ∧
      g.locates q (point w) r t := by
  obtain ⟨x,y,h,hx,h₀,j,k⟩ := h
  obtain ⟨w,l,n,ex,ey⟩ := read_nodal hq h hx a h₀
  exact ⟨w,l,n,by unfold Axes.locates; rw [ex,ey];exact ⟨j,k⟩⟩

theorem mark_read {a : K} {u : Mark S} (h : ReducedMark hq g a u) :
    ∃ w : PSˣ, constantCoeff w.val = a ∧ g.represents q (point w) u := by
  cases u with
  | none =>
    change a = 1 at h
    subst a
    refine ⟨1,by rw [Units.val_one,map_one],?_⟩
    change point (1:PSˣ) ∈ Subgroup.zpowers q
    rw [point,map_one]
    exact Subgroup.one_mem _
  | some u =>
    obtain ⟨r,t⟩ := u
    obtain ⟨w,l,n,j⟩ := point_read hq g (a:=a) (r:=r) (t:=t) h
    exact ⟨w,l,n,j⟩

end
end EPI.Elliptic.MarkedCubic
