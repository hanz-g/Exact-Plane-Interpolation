import EPIPaperICommonEqualRayFixedModel
import EPIPaperICommonNefPaperCriticalDegrees

/-! I, A. Select the marked model from Proposition 2.1 and use the paper's two ranges without an open-cap theorem. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.EqualRay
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
open EPI.Mixed EPI.Elliptic EPI.Mixed.Effective
variable {D : Div} {B : Powers} {z : ℚ} {A : MarkedRows v f s}
open BiranII EPI.Quartet.Criteria EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.CurveField
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.MarkedSlice
open TwoWeights TwoWeights.Disk
variable {j : Row} {x : Site} {r : ℝ} {q : TenOrders} {d : ℕ}
variable {V₀ : Cover T (μ • s)}
variable (H : LocalModel e v f s P T) (a₀ : FullPair (s:=s) (μ:=μ) P V₀ W)
  (l : A.fixedFast)
open EPI.Elliptic.FiniteMark FirstNormalNativeConductor
variable (n₀ : μ ≠ 0)

open ActualTail EPI.Moment.Rotation
variable {n : ℕ}

section
/-! I, §§11–12. Select throughout the paper's full intermediate range, including 8184 through 8207, from the same roster and the actual common geometry. -/
omit [CharZero K] [IsAlgClosed K] in
theorem slow_exponent_093 (h : 8184 ≤ n) (s : EPI.Tail.Strip d n) :
    5 ≤ (EPI.Mixed.numbers (system d n)).x := by
  change 5 ≤ -pair (((d:ℤ),fun _ => (n:ℤ)):Div) Cusp.slow
  rw [actual_tail_equal_slow_pair,neg_neg]
  change 5 ≤ 19*(n:ℤ)-6*(d:ℤ)
  by_contra! l
  have e : 19*(n:ℤ)+14 ≤ 6*((d:ℤ)+3) := by omega
  have q := pow_le_pow_left₀ (by positivity) e 2
  have m : 8184 ≤ (n:ℤ) := by omega
  nlinarith only [q,s.2.2.2,m,mul_nonneg (sub_nonneg.mpr m) (Int.natCast_nonneg n)]

include H in
theorem select_093 (h : 8184 ≤ n) (t : EPI.Tail.Strip d n) :
    ∃ u : EPI.Moment.Rotation.Model d n, Selected v d n u := by
  rcases lt_or_ge n 60000 with y|y
  · obtain ⟨u,_,p,hs,hc,l,hD⟩ := actual_middle_degree_selected_model d n h y t
    have k : 67 ≤ (actualTailResidual d n u.a u.b).1 := by omega
    exact ⟨u,slow_exponent_093 h t,Or.inr hs,hc,k,actual_middle_local_target_budget H p k l.contact⟩
  exact select H (by omega) t
end

section
/-! I, A. Start directly from the marked pair, with no conditional open-cap theorem in the construction of the model. Use only the critical-degree roster in §§12 and 13. -/
open EPI.Incidence.Coble.GeometricNef
variable {L : Type w} [Field L] {p : Ten → L × L}

def FastBounds093 (A : MarkedRows v f s) : Prop :=
  ∀ d n : ℕ, 8184 ≤ n → EPI.Tail.Strip d n →
    ∃ u : EPI.Moment.Rotation.Model d n, Selected v d n u ∧
      TwoBounds A (system d n) (powers u) u.z

include H a₀ l n₀ in
theorem from_fast_093 (tests : FastBounds093 A) (g : EPI.Ten.VeryGeneral p) :
    TheoremOneOne p := by
  apply (statement_093 g).mpr
  intro d m b s
  obtain ⟨u,j,t⟩ := tests d m b s
  exact at_order H a₀ l n₀ g j t

theorem fixed_093 (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ AlgebraicMarking e v y W ∧
        FullPair (s:=s) (μ:=μ) P V W ∧
        ∃ A : MarkedRows v f s, A.fixedFast ∧ ∃ N : A.G.rows, A.G.cls N ≠ 0 ∧
          (∀ d n : ℕ, 8184 ≤ n → EPI.Tail.Strip d n →
            ∃ u : EPI.Moment.Rotation.Model d n, Selected v d n u ∧
              TwoWeights.Branch.EllipticConclusion A.i N (system d n) A.C
                (powers u).a (powers u).b.toNat u.z) ∧
          (FastBounds093 A → ∀ {L : Type w} [Field L] {p : Ten → L × L},
            EPI.Ten.VeryGeneral p → TheoremOneOne p) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,_,_,l,_⟩ := central_marked_rows e
  obtain ⟨N,r,_⟩ := A.rigid_slow (on_smoothing H)
  refine ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,l,N,r,?_,fun k _ _ _ => from_fast_093 H h l n k⟩
  intro d j b x
  obtain ⟨u,q⟩ := select_093 H b x
  exact ⟨u,q,Selected.slow_all h n q N r⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
