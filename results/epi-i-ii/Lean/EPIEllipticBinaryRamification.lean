import EPIEllipticTateLineContinuousChange

/-! Substitute T to the e-th power simultaneously in the coefficient series and the Laurent field. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK' laurentRank
open scoped Valued
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {e : ℕ} (he : e ≠ 0)
open EPI.Incidence.Coble


def stretch (he : e ≠ 0) : P₀ →+* P₀ := (PowerSeries.expand e he).toRingHom

theorem stretch_injective : Function.Injective (stretch (K:=K) he) := by
  intro x y h
  ext n
  simpa only [stretch,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,coeff_expand_mul]
    using congrArg (coeff (e*n)) h

def ramify (he : e ≠ 0) : L₀ →+* L₀ :=
  IsFractionRing.map (stretch_injective (K:=K) he)

theorem ramify_apply (x : P₀) :
    ramify he (includePS K x) = includePS K (stretch he x) := by
  unfold ramify IsFractionRing.map
  exact IsLocalization.map_eq _ _

theorem ramify_parameter (K : Type*) [Field K] :
    ramify he (parameter K).val = (parameter K).val ^ e := by
  change ramify he (includePS K X) = (includePS K X)^e
  rw [ramify_apply,← map_pow]
  exact congrArg (includePS K) (PowerSeries.expand_X e he)

end
end EPI.Elliptic.Binary
