import EPIPaperICommonUnpointedAtClass
import EPIPaperICommonEqualPaperBothGoals

/-! Fix the choices preceding the upper estimates and deduce the corresponding conclusions from
the specified unpointed models. The equal-ray case uses no mixed hypothesis. -/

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
/-! I, A and B. Use the core unpointed degeneration only for a selected equal class or a single contact at the prescribed degree. -/
open EPI.Incidence.Coble.GeometricNef
open EPI.FastChain.Pole (longShort)
open EPI.FastChain.EqualRay (Subdivision subdivision)
variable {L : Type w} [Field L] {p : Ten → L × L}

/-- Only an unpointed model at one selected order per degree is required. -/
def EqualLifts093 (A : MarkedRows v f s) :=
  ∀ d n : ℕ, 8184 ≤ n → EPI.Tail.Strip d n →
    ∃ (t : EPI.Moment.Rotation.Model d n) (S : Subdivision t),
      Selected v d n t ∧ A.degenerates (system d n) t.r.n (longShort S)

/-- Only one contact and one choice of the two refined chains are needed. -/
def MixedLifts093 (A : MarkedRows v f s) (N : A.G.rows) :=
  ∀ j (q : TenOrders), InCap j q → Varied q →
    ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
      ∃ (σ : Equiv.Perm Ten) (B : Powers) (z : ℚ)
        (c : Chains (planeData (q ∘ σ) d) B z),
        AtContact A N (planeData (q ∘ σ) d) B z ∧ c.ranks.{u} ∧
          A.degenerates (planeData (q ∘ σ) d) (B.a.toNat-1) c.branches

omit [CharZero K] [IsAlgClosed K] in
theorem EqualLifts093.bounds (h : EqualLifts093 A) : FastBounds093 A := by
  intro d n b r
  obtain ⟨t,S,c,z⟩ := h d n b r
  exact ⟨t,c,A.equal_bounds z⟩

omit [CharZero K] [IsAlgClosed K] in
theorem MixedLifts093.bounds {N : A.G.rows} (h : MixedLifts093 A N) : MixedBounds093 A N := by
  intro j q b r d u w
  obtain ⟨σ,B,z,c,p,t,g⟩ := h j q b r d u w
  exact ⟨σ,B,z,p,A.varied_bounds p.tested.2.1.contact p.fastNeed_pos p.fastNeed_lt t g⟩
end

section
/-! I, A and B. Actual selected powers, contacts, ranked chains and both implications on a single fixed family. -/
open EPI.Incidence.Coble.GeometricNef
open EPI.FastChain.Pole (longShort)
open EPI.FastChain.EqualRay (Subdivision subdivision)
variable {L : Type w} [Field L] {p : Ten → L × L}

/-- All non-geometric choices, including the division indices, on the same
model. The equal assertion does not depend on any varied degeneration. -/
theorem prepare_lifts_093 (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ AlgebraicMarking e v y W ∧
        FullPair (s:=s) (μ:=μ) P V W ∧
        ∃ A : MarkedRows v f s, A.fixedFast ∧ ∃ N : A.G.rows, A.G.cls N ≠ 0 ∧
          (∀ d n : ℕ, 8184 ≤ n → EPI.Tail.Strip d n →
            ∃ t : EPI.Moment.Rotation.Model d n, Selected v d n t ∧ Nonempty (Subdivision t)) ∧
          (∀ j (q : TenOrders), InCap j q → Varied q →
            ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
              ∃ (σ : Equiv.Perm Ten) (B : Powers) (z : ℚ) (c : Chains (planeData (q ∘ σ) d) B z),
                AtContact A N (planeData (q ∘ σ) d) B z ∧ c.ranks.{u}) ∧
          (EqualLifts093 A → ∀ {L : Type w} [Field L] {p : Ten → L × L}
            (_ : EPI.Ten.VeryGeneral p), TheoremOneOne p) ∧
          (EqualLifts093 A → MixedLifts093 A N →
            ∀ {L : Type w} [Field L] [Infinite L] {p : Ten → L × L}
              (g : EPI.Ten.VeryGeneral p), TheoremB093 g) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,l,N,r,q,m,b⟩ := common_model_093.{u,w} e
  refine ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,l,N,r,?_,?_,
    fun x _ _ _ => from_fast_093 H h l n x.bounds,
    fun x y _ _ _ _ g => (b x.bounds y.bounds g).2⟩
  · intro d n a s
    obtain ⟨u,v,_⟩ := q d n a s
    exact ⟨u,v,subdivision u⟩
  intro j q a v d x z
  obtain ⟨σ,_,w⟩ := m j q a v
  obtain ⟨B,o⟩ := w d x z
  obtain ⟨u,_,p⟩ := o 0
  obtain ⟨c,t⟩ := selected_chains p.tested
  exact ⟨σ,B,u,c,p,t⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
