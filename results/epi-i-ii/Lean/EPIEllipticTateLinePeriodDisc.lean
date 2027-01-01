import EPIEllipticTateLineSpecializedPlane

/-! At a nonidentity class the period model supplies the entire smooth immersed disc, not only its first jets. -/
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


def OnDisc (hq : ‖(q:K)‖ < 1) (p : Kˣ) (z x y : Rₛ) : Prop :=
  PlaneBranch (algebraMap K S (tateCurveAt q hq).a₄)
    (algebraMap K S (tateCurveAt q hq).a₆)
    (algebraMap K S (tateUniformizationX q p))
    (algebraMap K S (tateUniformizationY q p)) z x y

theorem PlaneCoordinates.period_disc (h : p ∉ Subgroup.zpowers q) :
    OnDisc S hq p (overGerm S hq (by decide) p r.z)
      (overGerm S hq (by decide) p r.x) (overGerm S hq (by decide) p r.y) := by
  obtain ⟨a,b,c⟩ := r.affine S h
  exact ⟨by rw [isUnit_iff_constantCoeff,over_constant];exact a.isUnit,
    r.specialize S p,by rw [over_constant,over_constant,b],
    by rw [over_constant,over_constant,c],r.simple S p⟩

variable {S}

theorem PlaneCoordinates.match_disc (h : p ∉ Subgroup.zpowers q)
    {z x y : Rₛ} (k : OnDisc S hq p z x y) :
    ∃ (σ : Rₛ ≃ₐ[S] Rₛ) (t : Rₛˣ), ∀ a b c : S,
      t.val * σ (a • z + b • x + c • y) = r.line p a b c := by
  obtain ⟨σ,t,g,j,l⟩ := PlaneBranch.compare k (r.period_disc S h) (gradient S h)
  exact ⟨σ,t,compare_lines σ t g j l⟩

end
end EPI.Elliptic.TateLine
