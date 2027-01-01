import EPIPaperIAlgebraicGermMarkedCoordinates

/-! The algebraic marked surface at the smooth base point, with the same special, completed and geometric generic fibers. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)

variable {A B : Type u} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f} {V : Cover T s}
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K} {W : Ten → Fin 2 → PowerSeries K}
open EPI.Incidence.Coble.CenterMeet
attribute [local instance] RingHom.ker_isPrime

open EPI.Incidence.Coble.MarkedSmooth (Local)
open EPI.Incidence.Implicit
variable {β : Type} {x : Input → K} {G : β → Expression Input}
variable {ρ : RingAt G x →+* K} {σ : Local ρ →+* PowerSeries K}
variable [CharZero K] [IsAlgClosed K]

def familyAt (ρ : RingAt G x →+* K) : Ten → Fin 2 → Local ρ :=
  chosen (germ ρ (baseVar K Input)) (germ ρ ∘ unknown K)

structure AlgebraicFamily (e : FieldOfDefinition →+* K) (v : Ten → Geometric K × Geometric K)
    (W : Ten → Fin 2 → PowerSeries K) (σ : A →+* PowerSeries K)
    (δ : A →+* K) (Z : Ten → Fin 2 → A) : Prop where
  plane : ProjectiveMarks.MarkedPlane Z
  surface : RadialChart.Charts Z
  relative : (BlowCenter.exceptional Z).IsRelativeEffectiveCartier (BlowCenter.family Z)
  exceptionalSmooth : SmoothOfRelativeDimension 1 (ExceptionalLine.toGround Z)
  exceptionalProper : IsProper (ExceptionalLine.toGround Z)
  special : BlowBase.Fiber Z δ (specialList e)
  geometric : BlowBase.Fiber Z ((genericMap K).comp σ) (coordsOf v)
  disk : BlowBase.Fiber Z σ W
  marks : PlaneBase.change σ Z = W

theorem surface (h : Parametrized G x y ρ σ) (c : Classified V P y W) :
    AlgebraicFamily e v W σ (MarkedSmooth.value ρ) (familyAt ρ) := by
  have ch : PlaneBase.change σ (familyAt ρ) = W := by
    rw [familyAt,chosen_map,h.disk.image,h.on_inputs,same_marks c]
  have d := separate_reflect σ h.disk.reflects
    (Z:=familyAt ρ) (by rw [ch];exact ProjectiveMarks.lifted c.toMarkChanges)
  let := h.regular
  refine ⟨ProjectiveMarks.assembled d,RadialChart.charts d,ExceptionalLine.relative d,
    ExceptionalLine.smooth d,ExceptionalLine.proper _,BlowBase.fiber _ d ?_,
    BlowBase.fiber _ d ?_,BlowBase.fiber σ d ch,ch⟩
  · funext i j
    change MarkedSmooth.value ρ (familyAt ρ i j) = _
    rw [← h.residue]
    have w : σ (familyAt ρ i j) = W i j := congrFun (congrFun ch i) j
    rw [w]
    exact congrFun (c.toMarkChanges.marks i).1 j
  funext i j
  have w : σ (familyAt ρ i j) = W i j := congrFun (congrFun ch i) j
  exact (congrArg (genericMap K) w).trans (congrFun (c.toMarkChanges.marks i).2 j)

end
end EPI.Incidence.Coble.AlgebraicGerm
