import EPIPaperICommonApplicationSmallFastToPair
import EPIPaperICommonGermPropositionFiveOne
import EPIPaperICommonApplicationSectionNine

/-! Section 9 needs a single small fast test for a slow extension fixed before the powers -/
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



universe w
attribute [local instance] Hartogs.over



theorem small_to_nine {V : Cover T (μ • s)} (H : LocalModel e v f s P T)
    (A : MarkedRows v f s) (n : μ ≠ 0) (w₀ : FullPair (μ:=μ) (s:=s) P V W)
    (N : A.G.rows) (r : A.nonsplit N) (u : A.selectedSmall N)
    {L : Type w} [Field L] [CharZero L] {p : Ten → L × L} (g : EPI.Ten.VeryGeneral p) :
    GeometricNef.SectionNine g.inj :=
  model_to_nine H A (Or.inl (A.pair_on_small N ((A.nonsplit_iff N).mp r)
    (A.uniform_on_full_pair n w₀) u)) g

theorem geometric_elliptic_and_small (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V P y W ∧ AlgebraicMarking e v y W ∧
      FullPair (s:=s) (μ:=μ) P V W ∧
      ∃ A : MarkedRows v f s, A.ellipticStatement ∧
        ∃ N : A.G.rows, A.nonsplit N ∧ (A.selectedSmall N →
          ∀ {L : Type w} [Field L] [CharZero L] {p : Ten → L × L}
            (g : EPI.Ten.VeryGeneral p), GeometricNef.SectionNine g.inj) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,_⟩ := original_proposition_five_one e
  obtain ⟨N,r⟩ := q.1
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,N,r,fun b _ _ _ _ g =>
    small_to_nine H A n h N r b g⟩

end
end EPI.Incidence.Coble.AlgebraicGerm
