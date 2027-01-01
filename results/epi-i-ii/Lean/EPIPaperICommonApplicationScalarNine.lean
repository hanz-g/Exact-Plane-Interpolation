import EPIPaperICommonApplicationScalarTests
import EPIPaperICommonNefJetSectionNine

/-! A conditional route to Section 9 using only scalar line-bundle jets on the elliptic side and one test on their residual image. -/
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


open TwoWeights.Applications EPI.Directional SmoothingWithArcs

theorem scalar_to_nine (H : LocalModel e v f s P T) (A : MarkedRows v f s)
    (h : A.scalarTests) {L : Type*} [Field L] [CharZero L]
    {p : Ten → L × L} (g : EPI.Ten.VeryGeneral p) :
    GeometricNef.SectionNine g.inj :=
  by
  let := Deform.geometric_charZero K
  exact GeometricNef.section_nine g (A.scalar_sequence (on_smoothing H) H.fast_prime
    H.separate.1 (central_on H) (EPI.Mixed.on_surface H) h)

universe w

theorem complex_scalar_nine :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
    ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V P y W ∧ AlgebraicMarking (Marked.embed ℂ) v y W ∧
      FullPair (s:=s) (μ:=μ) P V W ∧
      ∃ A : MarkedRows v f s, A.scalarTests →
        ∀ {L : Type w} [Field L] [CharZero L] {p : Ten → L × L}
          (g : EPI.Ten.VeryGeneral p), GeometricNef.SectionNine g.inj := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,_⟩ := complex_geometric_tests
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,fun b _ _ _ _ g =>
    scalar_to_nine H A b g⟩


end
end EPI.Incidence.Coble.AlgebraicGerm
