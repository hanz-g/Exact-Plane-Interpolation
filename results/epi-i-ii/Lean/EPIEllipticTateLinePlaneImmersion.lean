import EPIEllipticTateLineMarkedLine

/-! At every lift of the crossing there is a line of exact order one, also after scalar extension. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
local notation "V₃" => Space q (-1) 3
variable {hq} (r : PlaneCoordinates q hq)
open EPI.Elliptic.MarkedChart
variable (S : Type*) [Field S] [Algebra K S]


theorem simple_net (p c : Kˣ) :
    ∃ f : Space q c 3, AtOrder 1 (overGerm S hq (by decide) p f) := by
  let _ := infinite_point hq
  let a := c / (-p⁻¹)
  obtain ⟨g,h⟩ := nonvanishing hq a p (by decide : 2 ≤ 2)
  have v : IsUnit (overGerm S hq (by decide) p g) := by
    rw [isUnit_iff_constantCoeff,over_constant,atValue]
    exact (h.isUnit.map (algebraMap K S))
  have w : ∃ f : Space q (a * (-p⁻¹)) 3, AtOrder 1 (overGerm S hq (by decide) p f) := by
    refine ⟨product g (single q (-p⁻¹)),?_⟩
    rw [over_mul S (by decide) (by decide) p g (single q (-p⁻¹))]
    exact (point_order S p p 1 le_rfl (iff_of_true rfl rfl)).unit_mul v
  rwa [show a * (-p⁻¹) = c from div_mul_cancel _ _] at w

theorem PlaneCoordinates.simple (p : Kˣ) :
    ∃ a b c : S, AtOrder 1 (r.line p a b c) := by
  obtain ⟨f,g⟩ := simple_net (hq:=hq) S p (-1)
  obtain ⟨a,b,c,k⟩ := r.lines f
  refine ⟨algebraMap K S a,algebraMap K S b,algebraMap K S c,?_⟩
  have e (x y : V₃) : overGerm S hq (by decide) p (x+y) =
      overGerm S hq (by decide) p x + overGerm S hq (by decide) p y := by
    simp only [overGerm,map_add]
  rwa [k,e,e,over_smul,over_smul,over_smul] at g

end
end EPI.Elliptic.TateLine
