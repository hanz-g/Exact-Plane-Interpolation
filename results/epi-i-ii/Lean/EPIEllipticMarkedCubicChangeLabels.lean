import EPIEllipticMarkedCubicQuadraticPeriod

/-! Changing the base parameter preserves the two residue labels, including the prescribed square-root sign. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Valued Classical
attribute [local instance] discreteK discreteK' laurentRank
variable {K : Type*} [Field K]
local notation "L" => LaurentSeries K
variable (e : PowerSeries K ≃ₐ[K] PowerSeries K)
open EPI.Incidence.Coble EPI.Incidence
variable {D : Coble.Div} (s : Torus K D)

def moveLabels (e : PowerSeries K ≃ₐ[K] PowerSeries K) (s : Torus K D) : Torus K D where
  base := s.base
  label := s.label
  pointRoot := Units.map e.toRingEquiv.toRingHom.toMonoidHom s.pointRoot
  line := Units.map e.toRingEquiv.toRingHom.toMonoidHom s.line
  start := MarkedChart.centre_fixed e s.start
  lineStart := MarkedChart.centre_fixed e s.lineStart

theorem move_root [CharZero K] :
    Units.map (reparam e).toMonoidHom (s.root^2) = (moveLabels e s).root^2 := by
  rw [map_pow]
  exact congrArg (fun x : Lˣ => x^2) (reparam_unit e s.pointRoot)

theorem move_line :
    Units.map (reparam e).toMonoidHom (unitMap (includePS K) s.line) =
      unitMap (includePS K) (moveLabels e s).line := reparam_unit e s.line

end
end EPI.Elliptic.MarkedCubic
