import EPIEllipticMarkedCubicOldPoints

/-! On the marked curve, a single integral comparison and the original projective coordinates suffice for both point tests. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
variable {q : (LaurentSeries K)ˣ} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable (δ : Fin 6 → PowerSeries K) (g : Axes (PowerSeries K))
local notation "ι" => includePS K
local notation "ψ" => algebraMap (LaurentSeries K) S
variable {c : VariableChange (PowerSeries K)}
    (k : Anchored c) (l : g.lead.val = δ 5)
    (e : c.map (includePS K) • tateCurveAt q hq = (g.change⁻¹ • curve δ).map (includePS K))

include k l e in
theorem read_original_point {a : K} {r t : S} (h : OldPoint δ g a r t) :
    ReducedPoint hq (((g.thenChange c).map ι).map ψ) a r t := by
  obtain ⟨Z,U,V,z,b,hx,hy,s⟩ := h
  obtain ⟨x,j,f⟩ := coordinate_divide z hx
  obtain ⟨y,n,p⟩ := coordinate_divide z hy
  have m := pass_to_affine hq δ (g.thenChange c) z j n b l
    (g.then_equation c ι _ δ e)
  obtain ⟨h₁,h₂⟩ := (g.preserve_ratio Z U V a k).mpr s
  obtain ⟨v₁,v₂⟩ := (g.thenChange c).rescale Z U V ι j n
  obtain ⟨h₃,h₄⟩ := smooth_laurent hq m v₁ v₂ a h₁ h₂
  refine ⟨_,_,m,h₃,h₄,?_⟩
  have t₁ : ψ x = r * ψ 1 := by rw [map_one,mul_one,f]
  have t₂ : ψ y = t * ψ 1 := by rw [map_one,mul_one,p]
  obtain ⟨c,d⟩ := ((g.thenChange c).map ι).rescale 1 x y ψ t₁ t₂
  rw [map_one,mul_one] at c d
  exact ⟨c.symm,d.symm⟩

include k l e in
theorem read_original_mark {a : K} {m : Mark S} (h : OldMark δ g a m) :
    ReducedMark hq (((g.thenChange c).map ι).map ψ) a m := by
  cases m with
  | none => exact h
  | some v =>
    obtain ⟨r,t⟩ := v
    exact read_original_point hq δ g k l e (a:=a) (r:=r) (t:=t) h

end
end EPI.Elliptic.MarkedCubic
