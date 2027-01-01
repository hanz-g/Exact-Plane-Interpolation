import EPIPaperICommonFastModelChartLifting
import TauCeti.AlgebraicGeometry.LineBundle.Power

/-! I, §7.1. On both charts all functions on the central fibre of the original family lift. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
variable (o : Old a h) (l : LabelFrame.Atlas V) (d : ModifiedFamily.Simultaneous a h)
  (r : CurveField.Rational V) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

section
/-! I, §7.1. All positive powers of the line of the pencil lift from the actual central fibre. -/
open Scheme.Modules
open BiranII.NativeClosedLineDiagram
open TauCeti (tensorPow)
variable (x : MarkedFamily A a h)

include o l d r g x in
theorem lift_quartic_powers (n : ℕ) :
    Lifts (actualSwiftScalarCentralToTotal V t) (tensorPow (poleLine x.markedCartier 4).obj (n+1)) := by
  have e : LineBundleClass.mk (poleLine x.markedCartier (4*(n+1))) =
      LineBundleClass.mk ((poleLine x.markedCartier 4).objTensorPow (n+1)) := by
    rw [mk_objTensorPow,pole_power,pole_power,pow_mul,inv_pow]
  obtain ⟨f⟩ := mk_eq_mk_iff.mp e
  have h : Lifts (actualSwiftScalarCentralToTotal V t)
      (poleLine x.markedCartier (4*(n+1))).obj :=
    (lift_poles o l d r g x _ (by omega)).2
  exact Lifts.change (show (poleLine x.markedCartier _).obj ≅
    ((poleLine x.markedCartier 4).objTensorPow (n+1)).obj from f) h
end

section
/-! I, §7.1. Functions on both charts of the actual special fibre lift to the regular total space. -/
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))

include o l d r g x in
theorem chart_surjective (i : Fin 2) :
    Function.Surjective ((actualSwiftScalarCentralToTotal V t).app (y.c ⁻¹ᵁ y.chart i)) := by
  have := x.smoothing.family.proper
  have sq := CurveEuler.central_square (e:=rfl) x.smoothing.central (swiftStrict V t)
  have : IsProper ((swiftStrict V t ⊔ SpecialUnion.special V t).subscheme ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback sq inferInstance
  have : AlgebraicGeometry.IsNoetherian (swiftStrict V t ⊔ SpecialUnion.special V t).subscheme :=
    isNoetherian_of_finiteType (_ ↘ Spec (.of K))
  rw [y.chart_eq]
  exact lift_regular _ _ _ (lift_quartic_powers o l d r g x)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
