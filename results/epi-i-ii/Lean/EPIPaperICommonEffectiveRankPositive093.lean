import EPIPaperICommonEffectiveRankPrecision093
import EPIPaperICommonEqualRayFixedModel

/-! I, §10.1. Both tests on the original elliptic curve for all nonnegative x. -/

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

section
/-! Geometric ranks for x nonnegative, on the actual labelled curve. -/
open EPI.Elliptic.Scalar TwoWeights.Branch
variable {m n : ℕ} {a : ℤ} {w : ℝ}

theorem effective_x (d m : ℕ) : (EPI.Mixed.numbers (system d m)).x = 19*(m:ℤ)-6*d := by
  rw [EPI.Elliptic.first_identity,k_formula]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Simultaneous ranks for every nonsplit row. The selection
of powers comes before, and is independent of, the row. -/
def EffectiveRanks (A : MarkedRows v f s) (d m : ℕ) (a : ℤ) (n : ℕ) (w : ℝ) : Prop :=
  ∀ N : A.G.rows, A.G.cls N ≠ 0 → EllipticConclusion A.i N (system d m) A.C a (n+1) w

include a₀ n₀ in
theorem effective_ranks_nonneg (h : EffectiveInput a (19*(m:ℤ)-6*d) n w)
    (x : 0 ≤ 19*(m:ℤ)-6*d) (o : EPI.Elliptic.Both (system d m) a n w) :
    EffectiveRanks A d m a n w := by
  rw [← effective_x] at h x
  have p : Nonnegative (system d m) :=
    ⟨Int.natCast_nonneg _,fun _ => Int.natCast_nonneg _⟩
  exact A.effective_on_row p h x o (A.labelled_on_full_pair n₀ a₀ (system d m) p x).forget
end

section
/-! Both alternatives of §10.1 for the entire nonnegative range. -/
variable {m n : ℕ} {a : ℤ} {w : ℝ}
variable {a' : ℤ} {n' : ℕ} {w' : ℝ}

include a₀ n₀ in
theorem effective_single_nonneg (h : EffectiveInput a (19*(m:ℤ)-6*d) n w)
    (x : 0 ≤ 19*(m:ℤ)-6*d) (q : EPI.Period.ShortRange d m ((n+1:ℕ):ℤ)) :
    EffectiveRanks A d m a n w := by
  apply effective_ranks_nonneg a₀ n₀ h x
  rw [← effective_x] at h
  exact both_of_absolute h.tests q

include a₀ n₀ in
theorem effective_pair_nonneg (h : EffectiveInput a (19*(m:ℤ)-6*d) n w)
    (k : EffectiveInput a' (19*(m:ℤ)-6*d) n' w')
    (x : 0 ≤ 19*(m:ℤ)-6*d)
    (p : EPI.Tail.Span d m ((n+1:ℕ):ℤ)) (q : EPI.Tail.Span d m ((n'+1:ℕ):ℤ))
    (l : 2 ≤ |(n:ℤ)-n'|) (r : |(n:ℤ)-n'| ≤ 4999) :
    EffectiveRanks A d m a n w ∨ EffectiveRanks A d m a' n' w' := by
  refine Or.imp (effective_ranks_nonneg a₀ n₀ h x) (effective_ranks_nonneg a₀ n₀ k x) ?_
  rw [← effective_x] at h k
  exact both_of_two h.tests k.tests p q l r
end

end
end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
