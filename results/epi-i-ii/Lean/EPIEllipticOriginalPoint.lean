import EPIEllipticPeriodParameter
import EPIEllipticDescentBound

/-! Start with the point p and the inverse Picard multiplier themselves, before choosing a root and a base change. -/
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

variable {q : PowerSeries K} {d : ℕ}

theorem original_torus [CharZero K] (D : Div) (σ : Fin 9 → Fin 9) (e : Fld →+* K)
    {p V : PowerSeries K} (h : PowerSeries.constantCoeff p = e ((EPI.Elliptic.w^4)⁻¹))
    (l : PowerSeries.constantCoeff V = e (scalar D 0 σ)) :
    ∃ s : Torus K D, s.base = e ∧ s.label = σ ∧ s.point.val = p ∧ s.line.val = V := by
  have a : e (EPI.Elliptic.w^(-2:ℤ)) ≠ 0 :=
    (map_ne_zero_iff e e.injective).mpr (zpow_ne_zero _ w_ne)
  have y : e (EPI.Elliptic.w^(-2:ℤ)) ^ 2 = PowerSeries.constantCoeff p := by
    rw [h,← map_pow,zpow_neg,zpow_ofNat,inv_pow,← pow_mul]
  obtain ⟨t,c,r⟩ := root_with_start (by decide : 0 < 2) a y
  have u : IsUnit t := by rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,c]; exact a
  have v : IsUnit V := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,l,map_ne_zero_iff e e.injective]
    exact scalar_ne _ _ _
  let z : Torus K D := ⟨e,σ,u.unit,v.unit,c,l⟩
  refine ⟨z,rfl,rfl,?_,rfl⟩
  change (u.unit^2).val = p
  rw [Units.val_pow_eq_pow_val,IsUnit.unit_spec,r]

def BaseParameter.pull (t : BaseParameter K q d) (z : Torus K D) : Torus K D where
  base := z.base
  label := z.label
  pointRoot := Units.map t.change.toRingHom.toMonoidHom z.pointRoot
  line := Units.map t.change.toRingHom.toMonoidHom z.line
  start := (t.start _).trans z.start
  lineStart := (t.start _).trans z.lineStart

theorem BaseParameter.pull_point (t : BaseParameter K q d) (z : Torus K D) :
    (t.pull z).point.val = t.change z.point.val := by
  rw [Torus.point,Torus.point,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_pow]
  rfl

end
end EPI.Incidence.Coble.SmoothingWithArcs
