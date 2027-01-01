import EPIPaperIAlgebraicGermSurface

/-! The geometric point factors through the actual fraction field of the algebraic germ. The surface, blowdown and exceptional ideal have compatible pullbacks. -/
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

def GenericFiber (Z : Ten → Fin 2 → A) (v : Ten → Geometric K × Geometric K)
    (σ : A →+* PowerSeries K) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra A L) (j : L →+* Geometric K),
    let ι := algebraMap A L
    IsFractionRing A L ∧ Function.Injective ι ∧
    j.comp ι = (genericMap K).comp σ ∧
    PlaneBase.change j (PlaneBase.change ι Z) = coordsOf v ∧
    BlowBase.Fiber Z ι (PlaneBase.change ι Z) ∧
    BlowBase.Fiber (PlaneBase.change ι Z) j (coordsOf v)

theorem has_fraction (R : Type u) [CommRing R] [IsDomain R] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L), IsFractionRing R L := by
  exact ⟨FractionRing R,inferInstance,inferInstance,inferInstance⟩

theorem lift_field {L E : Type u} [Field L] [Field E]
    [Algebra A L] [IsFractionRing A L] (τ : A →+* E) (inj : Function.Injective τ) :
    ∃ j : L →+* E, j.comp (algebraMap A L) = τ := by
  refine ⟨IsFractionRing.lift inj,?_⟩
  ext a
  exact IsFractionRing.lift_algebraMap inj a

omit [CharZero K] [IsAlgClosed K] in
theorem fraction [IsDomain A] {Z : Ten → Fin 2 → A} {π : A →+* PowerSeries K}
    (d : Separated Z) (h : Function.Injective π)
    (a : PlaneBase.change ((genericMap K).comp π) Z = coordsOf v) :
    GenericFiber Z v π := by
  obtain ⟨L,b,k,r⟩ := has_fraction A
  let ι := algebraMap A L
  let τ := (genericMap K).comp π
  have inj : Function.Injective τ := (generic_inj K).comp h
  obtain ⟨j,m⟩ := lift_field (L:=L) τ inj
  have eq : PlaneBase.change j (PlaneBase.change ι Z) = coordsOf v := by
    change PlaneBase.change (j.comp ι) Z = _
    exact (congrArg (fun g => PlaneBase.change g Z) m).trans a
  exact ⟨L,b,k,j,r,
    IsFractionRing.injective A L,m,eq,
    BlowBase.fiber ι d rfl,BlowBase.fiber j (PlaneBase.apart ι d) eq⟩

theorem function_field (h : Parametrized G x y ρ σ) (c : Classified V P y W) :
    GenericFiber (familyAt ρ) v σ := by
  have a := surface h c
  let := h.domain
  apply fraction a.plane.1 h.injective
  funext i k
  have z : σ (familyAt ρ i k) = W i k := congrFun (congrFun a.marks i) k
  exact (congrArg (genericMap K) z).trans (congrFun (c.toMarkChanges.marks i).2 k)

end
end EPI.Incidence.Coble.AlgebraicGerm
