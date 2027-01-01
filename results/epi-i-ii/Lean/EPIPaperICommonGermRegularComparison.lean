import EPIPaperICommonApplicationGraphTransfer
import EPIPaperICommonGermSinglePointRankInput
import EPIPaperICommonApplicationEffectiveGraph

/-! On one actual smoothing compare the regular model input to the tests for eventual and effective orders. -/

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

open ActualSecondGeometry EPI.Elliptic.MarkedCubic
open Thickness (baseMap)
attribute [local instance] Hartogs.over baseLaurent geometricAlgebraic
open TwoWeights.Lift (CentralAtlas)
universe w

section
/-! Either the direct graph with zero-preserving samples or the original lattice restrictions suffice on a fixed model. -/
theorem regular_model_to_section_nine (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V P y W ∧ AlgebraicMarking e v y W ∧
      FullPair (s:=s) (μ:=μ) P V W ∧
      ∃ A : MarkedRows v f s, A.ellipticStatement ∧ A.slowMatches ∧ A.fixedFast ∧
        (∃ N : A.G.rows, A.nonsplit N) ∧ (A.graphTests ∨ A.chainTests →
          ∀ {L : Type w} [Field L] [CharZero L] {p : Ten → L × L}
            (g : EPI.Ten.VeryGeneral p), GeometricNef.SectionNine g.inj) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,a,d,N,r,k⟩ := single_tests_to_section_nine.{u,w} e
  refine ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,a,d,⟨N,r⟩,?_⟩
  intro h _ _ _ _ g
  exact k (h.elim (A.single_of_graph N) (A.single_of_chains N)) g
end

section
/-! A single marked smoothing supplies all geometric conditions for the fast open-pencil argument. -/
open EPI.Mixed EPI.Elliptic EPI.Mixed.Effective
variable {D : Div} {B : Powers} {z : ℚ} {A : MarkedRows v f s}

theorem graph_for_each_slow_row (H : LocalModel e v f s P T)
    {V : Cover T (μ • s)} (a₀ : FullPair (s:=s) (μ:=μ) P V W)
    (l : A.fixedFast) (h : Contact B z) (a : 0 ≤ fastNeed D B z)
    (j : Joint.{u} D B z) (g : A.graphRestriction D B z Slots.positions) :
    ∀ N : A.G.rows, A.smallFastTest N D B z := by
  let _ := Deform.geometric_charZero K
  obtain ⟨_,_,_,_,_,_,_,_,_,_,o,_,_,_,r,_⟩ := a₀
  intro N
  exact A.survivors_of_graph N H.separate.1 H.fast_prime H.single.cross
    o r.pair l h a j g
end

end
end EPI.Incidence.Coble.AlgebraicGerm
