import EPIPaperIMarkedSmoothComparedPair

/-! The complete DVR form of Proposition 2.1, with the transverse affine chart, actual cohomology on arbitrary bases, compared conormal diagrams and the two semistable models. -/
namespace EPI.Incidence.Coble.MarkedSmooth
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

def CompleteDVR (e : FieldOfDefinition →+* K) : Prop :=
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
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

theorem proposition_2_1_DVR (e : FieldOfDefinition →+* K) : CompleteDVR e := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,b,m,r,a,t,h,d,z,i,q,m₀,F,S,p,o,j,ψ,θ,g,w⟩ :=
    SectionCurve.geometric e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,b,m,r,a,t,h,d,z,i,q,m₀,F,S,p,
    H.single.cross,marked_conclusion (marked_base (deformations H p)),o,j,ψ,θ,g,w⟩

theorem complex_DVR : CompleteDVR (Marked.embed ℂ) := proposition_2_1_DVR _

end
end EPI.Incidence.Coble.MarkedSmooth
