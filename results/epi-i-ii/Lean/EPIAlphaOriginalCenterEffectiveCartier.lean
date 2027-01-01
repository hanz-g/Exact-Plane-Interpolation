import EPI.SeamFiberEquationResult
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic

/-! The precise old strict sextic, on the very same actual first marked
family that produces both old smooth generic curves, is Cartier.
The slow central divisor has one additional E₀ factor. It is not the
different selected square-map sextic used later in §13.3. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.RadialChart
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : Cover Y s} {W : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]
variable {t : central e ⟶ Surface W}

theorem alpha_actual_center_effectiveCartier
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (FiberEquation.center V).IsEffectiveCartier := by
  have hS : ((slowIdeal V W).comap t).IsEffectiveCartier :=
    (a.family.surface.change h.square).2.isEffectiveCartier
  rw [FiberEquation.special_slow h a.family.toGlobal] at hS
  exact hS.of_mul_left

end
end EPI.Incidence.Coble.ActualSecondGeometry
