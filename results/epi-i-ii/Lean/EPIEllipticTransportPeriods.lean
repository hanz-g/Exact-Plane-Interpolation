import EPIEllipticTwoGon

/-! Base change transports the point, inverse Picard multiplier and both original Fourier multipliers. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

open EPI.Incidence.Coble.MarkedMeet
variable {u : Fin 2 → K}

open scoped LaurentSeries
variable {q : PowerSeries K} {d : ℕ} {l : ℕ → ℤ}

namespace BaseParameter
variable (t : BaseParameter K q d) (z : Torus K D)

theorem transport_unit (a : (PowerSeries K)ˣ) (n : ℤ) :
    t.change ((a ^ n).val) = ((Units.map t.change.toRingHom.toMonoidHom a)^n).val := by
  rw [← map_zpow]
  rfl

theorem pull_rho (n : ℤ) : ((t.pull z).rho n).val = t.change (z.rho n).val := by
  have h : Units.map t.change.toRingHom.toMonoidHom z.point = (t.pull z).point :=
    Units.ext (t.pull_point z).symm
  have e : Units.map t.change.toRingHom.toMonoidHom (-1:(PowerSeries K)ˣ) = -1 := by
    apply Units.ext
    change t.change (-1) = -1
    rw [map_neg,map_one]
  rw [Torus.rho,Torus.rho,Units.val_mul,Units.val_mul,Units.val_mul,Units.val_mul,
    map_mul,map_mul,t.transport_unit,t.transport_unit,e,h]
  rfl

theorem transport (n : ℤ) :
    t.φ (genericMap K z.point.val) =
      algebraMap (LaurentSeries K) (ClosureSeries K) (includePS K (t.pull z).point.val) ∧
    t.φ (genericMap K z.line.val) =
      algebraMap (LaurentSeries K) (ClosureSeries K) (includePS K (t.pull z).line.val) ∧
    t.φ (genericMap K (z.rho n).val) =
      algebraMap (LaurentSeries K) (ClosureSeries K) (includePS K ((t.pull z).rho n).val) := by
  rw [t.commutes,t.commutes,t.commutes,t.pull_point,t.pull_rho]
  exact ⟨rfl,rfl,rfl⟩

end BaseParameter

end
end EPI.Incidence.Coble.SmoothingWithArcs
