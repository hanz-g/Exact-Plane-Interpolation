import EPIPaperIAlgebraicGermSameFamily

/-! Both graphs, all intersections and the marked deformations for the given solution. -/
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
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

open EPI.Incidence.Coble.ProjCoordinates (single)
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve

open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Leading EPI.PolynomialJet
open EPI.Incidence.Coble.FiberEquation (center)
open EPI.Incidence.Coble.MarkLine (directionMap linear)

open EPI.Incidence.Coble.ModifiedCentre (Old seam swiftStrict gentleStrict)
variable [CharZero K] [IsAlgClosed K]
variable {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ BlowCenter.Surface W}
open EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.RulingPoint (Diagram)

open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftJoin gentleJoin)

open EPI.Incidence.Coble.Thickness (SmoothingData diskMap)

open EPI.Incidence.Coble.CurveEuler


open EPI.Incidence.Coble.SectionCurve (Numerical)

open EPI.Incidence.Coble.MarkedSmooth (MarkedConclusion marked_conclusion marked_base deformations)
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K} {μ : Geometric K}

def FullPair (P : Fin 2 → Geometric K) {μ : Geometric K} (V : Cover T (μ • s))
    (W : Ten → Fin 2 → PowerSeries K) : Prop :=
    LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ CurveField.Rational V ∧
        ∃ (a : FiberEquation.Complete V W) (t : BlowBase.central e ⟶ BlowCenter.Surface W)
          (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t),
          ModifiedFamily.Simultaneous a h ∧ (∀ x, ModifiedCentre.At V t x) ∧
          IntegralFiber.IntegralPair v f s ∧ Crossing.One v 67 f 6 s P ∧
          SmoothFiber.Pair (μ:=μ) (Y:=T) v f s V W ∧
          HasGenus (curveMap v 67 f) 2 ∧ HasGenus (curveMap v 6 s) 1 ∧
          Numerical v f s ∧ MarkedMeet.Crossing v f s P ∧ MarkedConclusion v f s ∧
          ∃ o : Old a h, OldNodes.Marking o ∧ ∃ ψ θ, Diagram a h ψ θ ∧
            SmoothingData (diskMap V t) (swiftStrict V t) (oldIdeal a h)
                    (alphaActualSecondExceptionalIdeal V t) (swiftJoin a h) (SpecialUnion.special V t) 22 ∧
                SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
                    (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2

theorem full_pair (H : LocalModel e v f s P T) (n : μ ≠ 0)
    {V : Cover T (μ • s)} (c : Classified V P y W) : FullPair (s:=s) (μ:=μ) P V W := by
  obtain ⟨l,b,m,r,a⟩ := original_family H n c
  obtain ⟨t,h,u,w⟩ := a.central.comparison
  have d := ModifiedFamily.simultaneous a r h
  have o := ModifiedCentre.old_components a h u w
  obtain ⟨ψ,θ,g⟩ := RulingPoint.diagram o l
  obtain ⟨i,q,m₀⟩ := Thickness.compare_original H n a
  have z := euler_unscaled o d n rfl r g
  obtain ⟨F,S⟩ := genera i q m₀.fast m₀.slow z
  have p := SectionCurve.numbers H i q m₀.fast m₀.slow F S z
  exact ⟨l,b,m,r,a,t,h,d,ModifiedCentre.atlas a h,i,q,m₀,F,S,p,H.single.cross,
    marked_conclusion (marked_base (deformations H p)),o,OldNodes.marking o l,ψ,θ,g,
    Thickness.simultaneous o d r g⟩

end
end EPI.Incidence.Coble.AlgebraicGerm
