import EPIPaperICommonEllipticUniformGap094
import EPIPaperICommonApplicationEllipticOriginalStatement
import EPIPaperICommonGermPropositionFiveOne

/-! Paper I, Proposition 5.1 on the same marked smoothing. -/

/-! The variable bound for b, both ranks and the top quotient. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}

open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type*} [Field F] [CharZero F] {S : Type*} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

theorem MarkedRows.ranks_below_gap
    (h : ∀ D : Div, Nonnegative D → 0 ≤ (EPI.Mixed.numbers D).x → A.SingleModel D)
    {B : ℝ} (hb : B < (73-23*EPI.Tail.r)/2) :
    ConeEventually (fun D m => ∀ t : ℝ, 0.095*t ≤ B*m → A.ellipticRanks D t)
      EPI.Tail.r (fun _ => 1) := by
  apply cone_of_sequences
  intro Q M s
  have g := scale_grows s.data.x (by unfold EPI.Mixed.X₀; linarith [EPI.Tail.root_bounds.2]) s.grows
  filter_upwards [pull_cone Branch.positive_interval s,interval_below_gap s hb,
    g.eventually (eventually_ge_atTop 5)] with i u f r
  have x : 5 ≤ (EPI.Mixed.numbers (Q i)).x := by exact_mod_cast r
  exact fun t ht _ _ _ y N w => A.elliptic_rank u.1 x (f t ht) (h _ u.1 u.2.1) N w y

/-- Proposition 5.1 with the choice of marked rows outside the quantifier on β. -/
def MarkedRows.ellipticStatement094 : Prop :=
  (∃ N : A.G.rows, A.nonsplit N) ∧
  ∀ β : ℝ, 0 < β → β < (73-23*Real.sqrt 10)/2 →
  ∃ ε > (0:ℝ), ∃ M > (0:ℝ), ∀ (D : Div) (m : ℝ), M ≤ m →
    |(D.1:ℝ)/m - Real.sqrt 10| < ε →
    (∀ j, |(D.2 j:ℝ)/m-1| < ε) →
    ∀ (a : ℤ) (b : ℕ) (z : ℝ) (eₛ : ℤ),
      (b:ℝ) ≤ β*m → 0 < z → z ≤ 1/2 → 1 < (a:ℝ)-z*b →
      2 * (-eₛ) = (b:ℤ)*((b:ℤ)-1-2*(EPI.Mixed.numbers D).x) -
        2 * ∑ j ∈ Finset.range b, (a - ⌊z*((b:ℝ)-j)⌋) →
      0 ≤ eₛ → eₛ ≤ (b:ℤ)-a-(EPI.Mixed.numbers D).x →
      ∀ N : A.G.rows, A.nonsplit N →
        (∀ j : ℕ, j ≤ b → (slowWeights a b z j : ℤ) = a - ⌊z*((b:ℝ)-j)⌋) ∧
        slowSections A.i N D A.C a b z (b-1) = ⊥ ∧
        (finrank K (slowSections A.i N D A.C a b z b):ℤ) =
          (b:ℤ)-a-(EPI.Mixed.numbers D).x-eₛ ∧
        Function.Injective (slowTop A.i N D A.C a b z) ∧
        (0 < (b:ℤ)-a-(EPI.Mixed.numbers D).x →
          (topCodim A.i N D A.C a b z : ℤ) = eₛ)

theorem MarkedRows.elliptic_statement094
    (r : ∃ N : A.G.rows, A.G.cls N ≠ 0)
    (h : ∀ D : Div, Nonnegative D → 0 ≤ (EPI.Mixed.numbers D).x → A.SingleModel D) :
    A.ellipticStatement094 := by
  obtain ⟨N,u⟩ := r
  refine ⟨⟨N,(A.nonsplit_iff _).mpr u⟩,?_⟩
  intro B _ hb
  obtain ⟨ε,e,M,w,F⟩ := A.ranks_below_gap h (B:=B) hb
  refine ⟨ε,e,M,w,?_⟩
  intro D m t d l a b z eₛ c p s g q lo hi R n
  have eq := (elliptic_loss_iff _).mp q
  subst eₛ
  have cut : 0.095*((b:ℝ)/0.095) = (b:ℝ) := by ring
  have y := F D m t ⟨d,l⟩ _ (cut.le.trans c) a b z
    ⟨cut.ge,p,s,g,lo,hi⟩ R ((A.nonsplit_iff _).mp n)
  exact ⟨elliptic_weights p g,y.predecessor,y.dimension,y.injective,y.codimension⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications

/-! Paper I, Proposition 5.1 on a single marked smoothing for all fixed admissible β. -/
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

def WithEllipticRanks094 (e : FieldOfDefinition →+* K) : Prop :=
  ∃ v f s P T, LocalModel e v f s P T ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V P y W ∧ AlgebraicMarking e v y W ∧ FullPair (s:=s) (μ:=μ) P V W ∧
      ∃ A : MarkedRows v f s, A.ellipticStatement094 ∧ A.slowMatches

theorem original_proposition_five_one094 (e : FieldOfDefinition →+* K) : WithEllipticRanks094 e := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,y₀⟩ := original_slow_comparison e
  obtain ⟨N,u,_⟩ := A.rigid_slow (SmoothingWithArcs.on_smoothing H)
  refine ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,A.elliptic_statement094 ⟨N,u⟩ ?_,y₀⟩
  exact fun D pos nx => (A.labelled_on_full_pair n h D pos nx).forget

theorem complex_proposition_five_one094 : WithEllipticRanks094 (Marked.embed ℂ) := original_proposition_five_one094 _

end
end EPI.Incidence.Coble.AlgebraicGerm
