import EPIPaperICommonEffectiveActual093
import EPIPaperICommonEffectiveRankPositive093
import EPIEllipticOriginalQuotients

/-! I, Proposition 10.1. Both pairs of constants on the original curve. Includes signed x and J, the printed floor sum and a selection valid for every nonsplit row. -/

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
/-! The effective criterion on all rows of the actual elliptic curve for either sign of x. -/
variable {m n : ℕ} {a : ℤ} {w : ℝ}
variable {a' : ℤ} {n' : ℕ} {w' : ℝ}

include a₀ n₀ in
theorem effective_ranks_all (h : EffectiveInput a (19*(m:ℤ)-6*d) n w)
    (o : EPI.Elliptic.Both (system d m) a n w) : EffectiveRanks A d m a n w := by
  rcases le_or_gt 0 (19*(m:ℤ)-6*d) with x|x
  · exact effective_ranks_nonneg a₀ n₀ h x o
  rw [← effective_x] at h x
  have p : Nonnegative (system d m) :=
    ⟨Int.natCast_nonneg _,fun _ => Int.natCast_nonneg _⟩
  exact A.effective_negative p h x o (A.zero_on_full_pair n₀ a₀ (system d m) p).forget

include a₀ n₀ in
theorem effective_single_all (h : EffectiveInput a (19*(m:ℤ)-6*d) n w)
    (q : EPI.Period.ShortRange d m ((n+1:ℕ):ℤ)) :
    EffectiveRanks A d m a n w := by
  apply effective_ranks_all a₀ n₀ h
  rw [← effective_x] at h
  exact both_of_absolute h.tests q

include a₀ n₀ in
theorem effective_pair_all (h : EffectiveInput a (19*(m:ℤ)-6*d) n w)
    (k : EffectiveInput a' (19*(m:ℤ)-6*d) n' w')
    (p : EPI.Tail.Span d m ((n+1:ℕ):ℤ)) (q : EPI.Tail.Span d m ((n'+1:ℕ):ℤ))
    (l : 2 ≤ |(n:ℤ)-n'|) (r : |(n:ℤ)-n'| ≤ 4999) :
    EffectiveRanks A d m a n w ∨ EffectiveRanks A d m a' n' w' := by
  refine Or.imp (effective_ranks_all a₀ n₀ h) (effective_ranks_all a₀ n₀ k) ?_
  rw [← effective_x] at h k
  exact both_of_two h.tests k.tests p q l r
end

section
/-! Return to b, the printed floor sum, and the two actual slow-section spaces. -/
open TwoWeights.Branch
variable {m b b' : ℕ} {a a' U V' : ℤ} {w w' : ℝ}

/-- The coefficient e_s in the printed order. The numerator in the last
term is always even, including even b. -/
def ellipticLoss (a x : ℤ) (b : ℕ) (w : ℝ) : ℤ :=
  (∑ i ∈ Finset.range b, (a - ⌊w*((b:ℝ)-i)⌋)) - (b:ℤ)*((b:ℤ)-1-2*x)/2

theorem ellipticLoss_eq (a x : ℤ) (b : ℕ) (w : ℝ) :
    ellipticLoss a x b w = EPI.Elliptic.loss a x b w := by
  have e := manuscript_loss a x b w
  unfold quotientLength at e
  unfold ellipticLoss
  omega

structure EllipticData (a x : ℤ) (b : ℕ) (w : ℝ) : Prop where
  length : 2 ≤ b
  speed : 0 < w
  bound : w ≤ 1/2
  gap : 1 < (a:ℝ) - w*b
  loss : 0 ≤ ellipticLoss a x b w
  budget : ellipticLoss a x b w ≤ (b:ℤ)-a-x

theorem EllipticData.input {x : ℤ} (h : EllipticData a x b w) :
    EffectiveInput a x (b-1) w := by
  have l := h.length
  refine ⟨by omega,h.speed,h.bound,?_,?_,?_⟩
  · rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
    exact h.gap
  · rw [Nat.sub_add_cancel (by omega),← ellipticLoss_eq]
    exact h.loss
  · rw [Nat.sub_add_cancel (by omega),Nat.cast_sub (by omega),Nat.cast_one,
      sub_add_cancel,← ellipticLoss_eq]
    exact h.budget

def EllipticRanks (A : MarkedRows v f s) (d m : ℕ) (a : ℤ) (b : ℕ) (w : ℝ) : Prop :=
  ∀ N : A.G.rows, A.G.cls N ≠ 0 →
    slowSections A.i N (system d m) A.C a b w (b-1) = ⊥ ∧
    (Module.finrank (Geometric K) (slowSections A.i N (system d m) A.C a b w b) : ℤ) =
      (b:ℤ)-a-(19*(m:ℤ)-6*d)-ellipticLoss a (19*(m:ℤ)-6*d) b w

omit [CharZero K] [IsAlgClosed K] in
theorem EffectiveRanks.printed (h : EffectiveRanks A d m a (b-1) w) (l : 2 ≤ b) :
    EllipticRanks A d m a b w := by
  intro N p
  have q := h N p
  rw [Nat.sub_add_cancel (by omega)] at q
  refine ⟨q.predecessor,?_⟩
  rw [q.dimension,effective_x,ellipticLoss_eq]
end

section
/-! Paper I, Proposition 10.1, in both printed ranges and both alternatives. -/
open TwoWeights.Branch
variable {m b b' : ℕ} {a a' U V' : ℤ} {w w' : ℝ}

/-- The effective elliptic criterion with the two pairs of constants
printed in §10.1. The successful choice works for all nonsplit rows. -/
def EffectiveCriterion (A : MarkedRows v f s) (d m : ℕ) (U B : ℤ) : Prop :=
  ∀ {a : ℤ} {b : ℕ} {w : ℝ}, EllipticData a (19*(m:ℤ)-6*d) b w →
    ((∀ i : ℤ, i = (b:ℤ)-1 ∨ i = b →
      3 ≤ |73*(m:ℤ)-23*d-2*i| ∧ |73*(m:ℤ)-23*d-2*i| ≤ U ∧
        i ≤ 10*|73*(m:ℤ)-23*d-2*i|) → EllipticRanks A d m a b w) ∧
    (∀ {a' : ℤ} {b' : ℕ} {w' : ℝ}, EllipticData a' (19*(m:ℤ)-6*d) b' w' →
      2 ≤ |(b:ℤ)-b'| → |(b:ℤ)-b'| ≤ B →
      EPI.Tail.Span d m b → EPI.Tail.Span d m b' →
      EllipticRanks A d m a b w ∨ EllipticRanks A d m a' b' w')

include a₀ n₀ in
theorem proposition_10_1 (D M : ℕ)
    (r : (U = 17000 ∧ V' = 99) ∨ (U = 1000000 ∧ V' = 4999)) :
    EffectiveCriterion A D M U V' := by
  intro a b w h
  have l := h.length
  have e : b-1+1 = b := by omega
  constructor
  · intro q
    refine EffectiveRanks.printed (effective_single_all a₀ n₀ h.input ?_) l
    rw [e]
    intro i k
    obtain ⟨u,v,z⟩ := q i k
    exact ⟨u,v.trans (by omega),z⟩
  intro a' b' w' h' lo hi p q
  have l' := h'.length
  have f : b'-1+1 = b' := by omega
  have g : (↑(b-1:ℕ):ℤ) - ↑(b'-1:ℕ) = (b:ℤ)-b' := by omega
  have t := effective_pair_all (A:=A) a₀ n₀ h.input h'.input
    (by rw [e];exact p) (by rw [f];exact q)
    (by rw [g];exact lo) (by rw [g];omega)
  exact t.imp (fun x => x.printed l) (fun y => y.printed l')
end

end
end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
