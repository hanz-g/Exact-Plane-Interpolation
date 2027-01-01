import EPIPaperIAlgebraicGermNeighborhood

/-! Spread out the same blow-up to a smooth affine neighborhood. The open immersion specifies the germ without a new choice of curve. -/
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

def affineMarks (G : β → Expression Input) (x : Input → K) : Ten → Fin 2 → RingAt G x :=
  chosen (toRing G x (baseVar K Input)) (toRing G x ∘ unknown K)

theorem affine_change (ρ : RingAt G x →+* K) :
    PlaneBase.change (algebraMap _ (Local ρ)) (affineMarks G x) = familyAt ρ := by
  rw [affineMarks,chosen_map]
  rfl

def FiniteSurface (ρ : RingAt G x →+* K) : Prop :=
  ∃ (D : Type u) (_ : CommRing D) (_ : Algebra K D)
      (r : RingAt G x →ₐ[K] D) (q : D →+* Local ρ),
    let Z := PlaneBase.change r.toRingHom (affineMarks G x)
    Algebra.Smooth K D ∧ Algebra.FiniteType K D ∧
    IsOpenImmersion (Spec.map (CommRingCat.ofHom r.toRingHom)) ∧
    q.comp r.toRingHom = algebraMap (RingAt G x) (Local ρ) ∧
    ProjectiveMarks.MarkedPlane Z ∧ RadialChart.Charts Z ∧
    (BlowCenter.exceptional Z).IsRelativeEffectiveCartier (BlowCenter.family Z) ∧
    SmoothOfRelativeDimension 1 (ExceptionalLine.toGround Z) ∧
    IsProper (ExceptionalLine.toGround Z) ∧
    BlowBase.Fiber Z q (familyAt ρ)

theorem spread (s : Algebra.IsSmoothAt K (RingHom.ker ρ)) (d : Separated (familyAt ρ)) :
    FiniteSurface ρ := by
  rw [← affine_change] at d
  obtain ⟨D,a,b,r,q,h,ft,o,p,c⟩ := around ρ s d
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing K D
  refine ⟨D,a,b,r,q,h,ft,o,p,ProjectiveMarks.assembled c,RadialChart.charts c,
    ExceptionalLine.relative c,ExceptionalLine.smooth c,ExceptionalLine.proper _,
    BlowBase.fiber q c ?_⟩
  change PlaneBase.change (q.comp r.toRingHom) (affineMarks G x) = _
  rw [p,affine_change]

end
end EPI.Incidence.Coble.AlgebraicGerm
