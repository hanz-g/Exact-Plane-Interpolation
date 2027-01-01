import EPIEllipticMarkedCubicTwoUnits
import EPIEllipticTorusPowers

/-! Two residue calculations on the same normalized cubic suffice to construct both formal units, including the sign of the square root. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
variable {q p : (LaurentSeries K)ˣ} {x y : LaurentSeries K} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S] (g : Axes S)
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
variable [CharZero K] (D : Coble.Div) (σ : Fin 9 → Fin 9) (b : Fld →+* K)

theorem two_labels {r t : S} {m : Mark S}
    (hP : ReducedPoint hq g (b (w ^ (-2:ℤ)) ^ 2) r t)
    (hT : ReducedMark hq g (b (scalar D 0 σ))⁻¹ m) :
    ∃ u : Torus K D, u.base = b ∧ u.label = σ ∧
      g.locates q (u.root^2) r t ∧ g.represents q (unitMap (includePS K) u.line)⁻¹ m := by
  obtain ⟨y,a,_,j⟩ := point_read hq g hP
  obtain ⟨z,l,n⟩ := mark_read hq g hT
  obtain ⟨v,s,e⟩ := square_unit y a
  let u : Torus K D := ⟨b,σ,v,z⁻¹,s,invert_unit z l⟩
  have h₁ : u.root^2 = Binary.point y := by
    rw [← e,Torus.root,Binary.point,unitMap,map_pow]
    rfl
  have h₂ : (unitMap (includePS K) u.line)⁻¹ = Binary.point z := by
    change (Binary.point z⁻¹)⁻¹ = Binary.point z
    rw [Binary.point,map_inv,inv_inv]
    rfl
  exact ⟨u,rfl,rfl,h₁.symm ▸ j,h₂.symm ▸ n⟩

end
end EPI.Elliptic.MarkedCubic
