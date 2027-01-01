import EPIPaperIConormalSmoothing
import EPIPaperISectionCurveDegree

/-! The simultaneous conormal construction and the two obstruction ranks belong to the named curves. -/
namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.PlaneBase (ofRing)
universe u
variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

open EPI.ActualNormalConnecting
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open ProjectiveMarks BlowCenter BlowBase CentreCohomology
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open Hartogs
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (graded)
attribute [local instance] MvPolynomial.gradedAlgebra Hartogs.over
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div} {f : Bridge.Bin K}


open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.Normal (Coker)
open EPI.Incidence.Coble.Cusp (fast slow)
open EPI.Incidence.Coble.FiberEquation (curve)
open EPI.Incidence.Coble.CurveEuler (curveMap On HasGenus)
variable {b : ℕ}

open EPI.Incidence.Coble.Normal (Geometric)
open EPI.Incidence.Coble.LocalDisk (LocalModel)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.TangentBase (ConormalPair)
attribute [local instance 2100] Field.toCommRing

structure SamePair (v : Ten → K × K) (f s : Bin K) : Prop where
  matched : ∃ (e : Function.Injective v) (C : Realized K (Hartogs.strict v fast))
    (B : Realized K (Hartogs.strict v slow)),
    C.ideal = curve v 67 f ∧ B.ideal = curve v 6 s ∧
    (planeEquiv e fast C.section₀).val = f ∧ (planeEquiv e slow B.section₀).val = s ∧
    TangentBase.Matched v f s C B (TangentBase.simultaneous e)
  swift : NormalData K (curve v 67 f) 10
  gentle : NormalData K (curve v 6 s) 1

theorem same_pair [CharZero K] {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
    (h : LocalModel e v f s P Z) : SamePair v f s := by
  obtain ⟨m,C,B,x,y,j⟩ := conormal_on h
  have p := h.fast_smooth.actual
  have q := h.smooth.actual
  exact ⟨⟨m,C,B,actual_ideal m p C,actual_ideal m q B,x,y,j⟩,
    (actual_normal m p C h.rigid.2.2.2.1).1,
    (actual_normal m q B h.rigid.2.2.2.2).1⟩

end
end EPI.Incidence.Coble.SectionCurve
