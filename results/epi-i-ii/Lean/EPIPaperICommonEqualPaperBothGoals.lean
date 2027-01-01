import EPIPaperICommonEqualPaperSelectedModel
import EPIPaperICommonApplicationNodalFamily
import EPIPaperICommonEqualRayLargeScale

/-! I, A and B. It suffices to test the two ranks on the homogeneous roster and one angular contact per mixed trial. All choices use the same marked pair. -/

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
/-! I, A and B. Only produce the low nodal family for an actually selected class. The homogeneous input to Theorem B is then supplied by Theorem A. -/
open EPI.Incidence.Coble.GeometricNef
variable {L : Type w} [Field L] {p : Ten → L × L}

omit [CharZero K] [IsAlgClosed K] in
theorem FastBounds093.of_nodal
    (h : ∀ d n : ℕ, 8184 ≤ n → EPI.Tail.Strip d n →
      ∃ t : EPI.Moment.Rotation.Model d n, Selected v d n t ∧ A.nodalFamily t) :
    FastBounds093 A := by
  intro d n j b
  obtain ⟨t,u,w⟩ := h d n j b
  exact ⟨t,u,w.one.both.test⟩

include H a₀ l n₀ in
theorem homogeneous_upper_093 (h : FastBounds093 A) : EPI.Ten.Nagata.StripUpper := by
  obtain ⟨p,g⟩ := EPI.Ten.very_general ℝ
  have t := from_fast_093 H a₀ l n₀ h g
  intro d n _
  exact ((at_minimum g d n).mp ((statement_eq g.inj d n).mp (t d n))).le
end

section
/-! I, B. It suffices to fill in the two bounds on one chosen contact for each required degree, without the independent absolute checks. -/
open EPI.Incidence.Coble.GeometricNef
variable {L : Type w} [Field L] {p : Ten → L × L}

def MixedBounds093 (A : MarkedRows v f s) (N : A.G.rows) : Prop :=
  ∀ j (q : TenOrders), InCap j q → Varied q →
    ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
      ∃ (σ : Equiv.Perm Ten) (B : Powers) (z : ℚ),
        AtContact A N (planeData (q ∘ σ) d) B z ∧
          TwoBounds A (planeData (q ∘ σ) d) B z

include H a₀ l in
theorem mixed_from_bounds_093 {N : A.G.rows} (b : MixedBounds093 A N) (j : Row) :
    MixedStrip j := by
  intro q k n d u w
  obtain ⟨σ,B,z,a,r⟩ := b j q k n d u w
  have t := a.tested.2.1
  have p := fast_on_row H a₀ l t.contact a.fastNeed_pos.le r.pencils N
  exact upper_of_exact (A.target_contact N H.separate.1 H.separate.2
    a.plane.1 t a.degrees a.target a.slowRank p)

include H a₀ n₀ in
theorem comparison_suffices_093 {N : A.G.rows} (b : A.G.cls N ≠ 0) (g : Comparison A) :
    MixedBounds093 A N := by
  intro j q p n d u w
  obtain ⟨σ,_,k⟩ := angular_contacts H a₀ n₀ b p n
  obtain ⟨B,f⟩ := k d u w
  obtain ⟨z,_,a⟩ := f 0
  exact ⟨σ,B,z,a,g _ _ _ a.tested.2.1.contact a.fastNeed_pos.le a.tested.shear⟩
end

section
/-! I, A and B. Split the remaining fast tests into the homogeneous orders and the selected nonconstant angular data on the very same family and slow row. -/
open EPI.Incidence.Coble.GeometricNef
variable {L : Type w} [Field L] {p : Ten → L × L}

include H a₀ l n₀ in
theorem both_093 [Infinite L] {N : A.G.rows}
    (equal : FastBounds093 A) (varied : MixedBounds093 A N)
    (g : EPI.Ten.VeryGeneral p) : TheoremOneOne p ∧ TheoremB093 g :=
  ⟨from_fast_093 H a₀ l n₀ equal g,
    theoremB093 g (mixed_from_bounds_093 H a₀ l varied) (homogeneous_upper_093 H a₀ l n₀ equal)⟩

theorem common_model_093 (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ AlgebraicMarking e v y W ∧
        FullPair (s:=s) (μ:=μ) P V W ∧
        ∃ A : MarkedRows v f s, A.fixedFast ∧ ∃ N : A.G.rows, A.G.cls N ≠ 0 ∧
          (∀ d n : ℕ, 8184 ≤ n → EPI.Tail.Strip d n →
            ∃ u : EPI.Moment.Rotation.Model d n, Selected v d n u ∧
              TwoWeights.Branch.EllipticConclusion A.i N (system d n) A.C
                (powers u).a (powers u).b.toNat u.z) ∧
          (∀ j q, InCap j q → Varied q → AngularContacts A N q) ∧
          (FastBounds093 A → MixedBounds093 A N →
            ∀ {L : Type w} [Field L] [Infinite L] {p : Ten → L × L}
              (g : EPI.Ten.VeryGeneral p), TheoremOneOne p ∧ TheoremB093 g) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,l,N,r,q,_⟩ := fixed_093.{u,w} e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,l,N,r,q,
    fun _ _ => angular_contacts H h n r,fun a b _ _ _ _ => both_093 H h l n a b⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
