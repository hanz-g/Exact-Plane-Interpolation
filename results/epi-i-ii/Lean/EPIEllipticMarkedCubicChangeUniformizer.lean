import EPIEllipticMarkedCubicBothLabels
import EPIEllipticBinaryExtendPeriod
import EPIEllipticMarkedChartBranchIsomorphism

/-! An automorphism of the valuation ring acts on Laurent series. It preserves the unit ball and acts on the images of integral units. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "PS" => PowerSeries K
local notation "L" => LaurentSeries K
variable (e : PowerSeries K ≃ₐ[K] PowerSeries K)

def reparam (e : PowerSeries K ≃ₐ[K] PowerSeries K) : L →+* L :=
  IsFractionRing.map (j:=e.toRingEquiv.toRingHom) e.injective

theorem reparam_apply (x : PS) :
    reparam e (includePS K x) = includePS K (e x) := by
  unfold reparam IsFractionRing.map
  exact IsLocalization.map_eq _ _

theorem reparam_unit (v : PSˣ) :
    Units.map (reparam e).toMonoidHom (unitMap (includePS K) v) =
      unitMap (includePS K) (Units.map e.toRingEquiv.toRingHom.toMonoidHom v) :=
  Units.ext (reparam_apply e v.val)

theorem reparam_ball {x : L} (h : ‖x‖ ≤ 1) : ‖reparam e x‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff,LaurentSeries.val_le_one_iff_eq_coe] at h ⊢
  obtain ⟨a,l⟩ := h
  refine ⟨e a,?_⟩
  rw [← l]
  exact (reparam_apply e a).symm

end
end EPI.Elliptic.MarkedCubic
