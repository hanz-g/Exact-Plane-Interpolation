import EPIEllipticBinaryRamifiedContinuity

/-! The same marking and residue labels persist at every positive ramification index, including both normalized periods of a test. -/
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
open EPI.Incidence
variable {D : Coble.Div} (s : Torus K D)


def pullLabels (he : e ≠ 0) (s : Torus K D) : Torus K D where
  base := s.base
  label := s.label
  pointRoot := Units.map (stretch (K:=K) he).toMonoidHom s.pointRoot
  line := Units.map (stretch (K:=K) he).toMonoidHom s.line
  start := (constantCoeff_expand e he s.pointRoot.val).trans s.start
  lineStart := (constantCoeff_expand e he s.line.val).trans s.lineStart

theorem ramify_unit (v : P₀ˣ) :
    Units.map (ramify (K:=K) he).toMonoidHom (unitMap (includePS K) v) =
      unitMap (includePS K) (Units.map (stretch (K:=K) he).toMonoidHom v) :=
  Units.ext (ramify_apply he v.val)

theorem ramify_root [CharZero K] :
    Units.map (ramify (K:=K) he).toMonoidHom (s.root^2) = (pullLabels he s).root^2 := by
  rw [map_pow]
  exact congrArg (fun x : L₀ˣ => x^2) (ramify_unit he s.pointRoot)

theorem ramify_line :
    Units.map (ramify (K:=K) he).toMonoidHom (unitMap (includePS K) s.line) =
      unitMap (includePS K) (pullLabels he s).line := ramify_unit he s.line

theorem ramify_nome (K : Type*) [Field K] {t : ℕ} (v : 4*t ≠ 0) :
    Units.map (ramify (K:=K) v).toMonoidHom (parameter K) = nome K t := by
  have e : Units.map (ramify (K:=K) v).toMonoidHom (parameter K) = (parameter K)^(4*t) :=
    Units.ext (by rw [Units.val_pow_eq_pow_val];exact ramify_parameter v K)
  rw [e,nome,← zpow_natCast,Nat.cast_mul,Nat.cast_ofNat]

end
end EPI.Elliptic.Binary
