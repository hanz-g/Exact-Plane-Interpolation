import EPIEllipticMarkedCubicFixedRatio

/-! In any chosen integral affine chart, the input uses only the primitive homogeneous equation, the generic ratios and the smooth special reading of the two sections U and V. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
local notation "L" => LaurentSeries K
variable {q : (LaurentSeries K)ˣ} (hq : ‖(q:LaurentSeries K)‖ < 1)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable (δ : Fin 6 → PowerSeries K) (g : Axes (PowerSeries K))
local notation "ι" => includePS K
local notation "ψ" => algebraMap (LaurentSeries K) S

def OldPoint (a : K) (r t : S) : Prop :=
  ∃ Z U V : PS, Z ≠ 0 ∧ raw δ Z U V = 0 ∧
    ψ (ι U) = r * ψ (ι Z) ∧ ψ (ι V) = t * ψ (ι Z) ∧
    g.Label Z U V a

def OldMark (a : K) (m : Mark S) : Prop :=
  match m with
  | none => a = 1
  | some (r,t) => OldPoint δ g a r t

theorem coordinate_divide {Z U : PS} {r : S} (k : Z ≠ 0) (a : ψ (ι U) = r*ψ (ι Z)) :
    ∃ x : L, ι U = x*ι Z ∧ ψ x = r := by
  have e : ι Z ≠ 0 :=
    (map_ne_zero_iff ι (show Function.Injective ι from IsFractionRing.injective _ _)).mpr k
  refine ⟨ι U / ι Z,(div_mul_cancel₀ _ e).symm,?_⟩
  rw [map_div₀,a,mul_div_cancel_right₀ _ ((map_ne_zero_iff ψ (algebraMap L S).injective).mpr e)]

theorem pass_to_affine {Z U V : PS} {x y : L}
    (z : Z ≠ 0) (a : ι U = x*ι Z) (b : ι V = y*ι Z) (h : raw δ Z U V = 0)
    (l : g.lead.val = δ 5)
    (e : g.change.map ι • tateCurveAt q hq = (curve δ).map ι) :
    (tateCurveAt q hq).toAffine.Equation
      ((g.map ι).first 1 x) ((g.map ι).second 1 x y) := by
  have v : ι Z ≠ 0 :=
    (map_ne_zero_iff ι (show Function.Injective ι from IsFractionRing.injective _ _)).mpr z
  rw [affine_iff]
  apply ((g.map ι).equation _ _ _ _ (ι ∘ δ) (congrArg ι l)
    (e.trans (map_curve ι δ))).mpr
  exact raw_on_affine Z U V ι δ h (isUnit_iff_ne_zero.mpr v) a b

end
end EPI.Elliptic.MarkedCubic
