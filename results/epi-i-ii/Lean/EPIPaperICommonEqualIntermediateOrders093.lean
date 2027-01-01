import EPIPaperICommonApplicationSignedComparison
import EPIPaperICommonFastModelOnTheChosenPair
import EPIPaperICommonRosterAllExponents093

/-! I, Proposition 12.2. The original criteria on the same model for every certified row, without the sextic matrix. -/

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
variable (c : Classified V₀ P y W)

section
/-! Use the actual signed surface dimensions and the original short elliptic tests. -/
open EPI.Elliptic.Scalar TwoWeights.Branch EPI.Elliptic.Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
attribute [local instance] discreteK discreteK'
variable {u : EPI.Moment.Rotation.Model d n}

include H in
theorem signed_budget (p : EPI.Tail.Middle.residualTests d n u.a u.b) :
    signedTarget v (EPI.Mixed.residual (system d n) (powers u))
      (fastNeed (system d n) (powers u) u.z) (slowNeed (system d n) (powers u) u.z)
      (pair (EPI.Mixed.residual (system d n) (powers u)) slow) ≤ max 0 (euler (system d n)) := by
  have t := actual_parameters_slow_data u.parameters
  have hR := actual_uniform_residual_eq d n t.contact
  have hL : fastNeed (system d n) (powers u) u.z +
      slowNeed (system d n) (powers u) u.z = EPI.Tail.δ d n u.a u.b := by
    unfold system powers
    rw [actual_uniform_fast_need,actual_uniform_slow_need,EPI.Tail.split]
  have hb := actual_original_middle_residuals H p
  unfold signedTarget
  rw [hL]
  unfold system powers
  rw [hR,actual_tail_residual_slow_pair,actual_tail_equal_euler]
  exact max_le hb.1 (by
    have h := hb.2
    unfold EPI.Tail.H at h
    omega)

include a₀ n₀ in
theorem short_slow (x : 5 ≤ 19*(n:ℤ)-6*d) (k : EPI.Tail.ShortSpan d n u.b)
    (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    EllipticConclusion A.i N (system d n) A.C (powers u).a (powers u).b.toNat u.z := by
  have p : Nonnegative (system d n) :=
    ⟨Int.natCast_nonneg _,fun _ => Int.natCast_nonneg _⟩
  obtain ⟨rd,B⟩ := actual_parameters_finite_determinants u.parameters (Or.inr k)
    (EPI.Incidence.Marked.place.short k)
  have j : 5 ≤ (EPI.Mixed.numbers (system d n)).x := by
    change 5 ≤ -pair (((d:ℤ),fun _ => (n:ℤ)):Div) Cusp.slow
    rw [actual_tail_equal_slow_pair,neg_neg]
    exact x
  have g := (A.labelled_on_full_pair n₀ a₀ (system d n) p (by omega)).forget
  exact rank_on_row (A:=A) (D:=system d n) (B:=powers u) (z:=u.z)
    p rd j B g N r
end

section
/-! Apply the signed comparison to all certified orders, including the 829 below 8184. -/
open EPI.FastChain.EqualRay (subdivision)
open EPI.Tail.Middle.One (Step)
open EPI.Incidence.Coble.GeometricNef EPI.TenSmall EPI.Sextic EPI.Ten.Nagata

include H a₀ l n₀ c in
theorem accepted_disk {u : EPI.Moment.Rotation.Model d n}
    (p : EPI.Tail.Middle.residualTests d n u.a u.b) (k : EPI.Tail.ShortSpan d n u.b)
    (x : 5 ≤ 19*(n:ℤ)-6*d) (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    ExactOnDisk v (system d n) (lengthAt (powers u) u.z) := by
  obtain ⟨S⟩ := subdivision u
  have t : TwoBounds A (system d n) (powers u) u.z :=
    A.equal_bounds (FastModel.equal_degenerates n₀ c a₀ S)
  have sl := actual_parameters_slow_data u.parameters
  have a : 0 ≤ fastNeed (system d n) (powers u) u.z :=
    (actual_parameters_fast_bounds u.parameters).1
  have b := fast_on_row H a₀ l sl.contact a t.pencils N
  have z := A.signed_contact N H.separate.1 H.separate.2 (Int.natCast_nonneg d)
    sl (short_slow (u:=u) a₀ n₀ x k N r) b
  exact z.optimal (Int.natCast_nonneg d) (signed_budget (u:=u) H p)

variable {L : Type w} [Field L] {p : Ten → L × L}

/- Use the criterion of §11, even for rows with small multiplicity. Neither the sextic matrix
nor Theorem A is used. -/
include H a₀ l n₀ c in
theorem accepted_exact (N : A.G.rows) (r : A.G.cls N ≠ 0)
    (g : EPI.Ten.VeryGeneral p) (s : Step d n) : TheoremOneOneAt p d n := by
  obtain ⟨u,Y,rfl,rfl,w,k,x⟩ := s
  let v₀ := EPI.Moment.Rotation.Finite.model w
  have h := accepted_disk (u:=v₀) H a₀ l n₀ c k w.span x N r
  apply (statement_eq g.inj _ _).mpr
  apply (at_minimum g _ _).mpr
  rw [χ_pospart,← EPI.TenSmall.length_eq]
  exact (exact_formula (v:=v) (q:=EPI.TenSmall.orders u.m) (d:=u.d)
    (σ:=Equiv.refl Ten) h).1
end

section
/-! Paper I, Proposition 12.2 on the actual marked blowup, by the criterion of §11. -/
open EPI.Tail.Middle.One (Step all_steps)
open EPI.Incidence.Coble.GeometricNef
variable {L : Type w} [Field L] {p : Ten → L × L}

/-- All 9237 certified pairs use the actual linked comparison on the same fixed model. The 499
remaining pairs are explicitly excluded here. -/
theorem proposition_12_2 (g : EPI.Ten.VeryGeneral p) :
    ∃ U S : Finset (ℕ × ℕ), U.card = 9736 ∧ S.card = 499 ∧ (U \ S).card = 9237 ∧
      ((U \ S).filter (fun t => 8184 ≤ t.2)).card = 8408 ∧ S ⊆ U ∧
      (∀ d m : ℕ, (d,m) ∈ U ↔ 1 ≤ m ∧ m < 60000 ∧ EPI.Tail.Strip d m) ∧
      (∀ d m, (d,m) ∈ S → m < 8184) ∧
      ∀ d m, (d,m) ∈ U \ S → Step d m ∧ TheoremOneOneAt p d m := by
  obtain ⟨U,S,a,b,t,u,e,i,j,k⟩ := all_steps
  obtain ⟨v,f,s,P,T,H,μ,n₀,V,y,W,c,_,h,A,_,_,l,_⟩ :=
    central_marked_rows EPI.Incidence.Marked.loc
  obtain ⟨N,r,_⟩ := A.rigid_slow (on_smoothing H)
  exact ⟨U,S,a,b,t,u,e,i,j,fun d m z =>
    ⟨k d m z,accepted_exact H h l n₀ c N r g (k d m z)⟩⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
