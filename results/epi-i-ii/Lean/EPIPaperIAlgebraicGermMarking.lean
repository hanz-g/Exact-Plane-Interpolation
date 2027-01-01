import EPIPaperIAlgebraicGermGlobalEquations

/-! The finite type presentation, one dimensional germ, formal solution and the generic point all use the same tuple of coordinates. -/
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

def AlgebraicMarking (e : FieldOfDefinition →+* K) (v : Ten → Geometric K × Geometric K)
    (y : Input → PowerSeries K) (W : Ten → Fin 2 → PowerSeries K) : Prop :=
  ∃ (x : Input → K) (ι : Type) (_ : Fintype ι) (H : ι → Expression Input)
      (a : Smoothing.Output → ι) (ρ : RingAt H x →+* K) (σ : Local ρ →+* PowerSeries K),
    PowerSeries.constantCoeff ∘ y = x ∧ Implicit.run Smoothing.equations PowerSeries.X y = 0 ∧
    (∀ i, H (a i) = Smoothing.equations i) ∧ Function.Bijective (differential H x) ∧
    Implicit.run Smoothing.equations (toRing H x (baseVar K Input)) (toRing H x ∘ unknown K) = 0 ∧
    Implicit.run Smoothing.equations (germ ρ (baseVar K Input)) (germ ρ ∘ unknown K) = 0 ∧
    Parametrized H x y ρ σ ∧ Expansion σ (germ ρ (baseVar K Input)) ∧
    FiniteSurface ρ ∧ AlgebraicFamily e v W σ (MarkedSmooth.value ρ) (familyAt ρ) ∧
    GenericFiber (familyAt ρ) v σ

theorem marking (b : Implicit.run Smoothing.equations 0 x = 0)
    (q : AlgebraicSolution Smoothing.equations x y) (c : Classified V P y W) :
    AlgebraicMarking e v y W := by
  obtain ⟨ι,i,H,a,ρ,σ,m,d,p,z,r⟩ := q.affine
  have t := surface p c
  exact ⟨x,ι,i,H,a,ρ,σ,q.reduction,q.equations,m,d,
    global_equations m b (RingHom.id _),r,p,z,spread p.smooth t.plane.1,t,function_field p c⟩

end
end EPI.Incidence.Coble.AlgebraicGerm
