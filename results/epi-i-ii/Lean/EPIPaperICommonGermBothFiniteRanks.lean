import EPIPaperICommonGermEffectiveModel
import EPIPaperICommonApplicationRanksAtLabel
import EPIPaperICommonTwinOriginal

/-! A single nonsplit elliptic row works on the smooth pair throughout both strips. -/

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
/-! Both elliptic ranks on the geometric pair for the chosen orders and every nonsplit extension, with no asymptotic threshold. -/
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
include H a₀ n₀

omit H in
theorem elliptic_at_order (p : Nonnegative D) (t : 5 ≤ (EPI.Mixed.numbers D).x)
    (h : SlowData D B z) (c : Two D actualOriginalFiniteMarkLabel B.b)
    (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    TwoWeights.Branch.EllipticConclusion A.i N D A.C B.a B.b.toNat z :=
  A.finite_contact p t (A.labelled_on_full_pair n₀ a₀ D p (by omega)) N r h c

theorem finite_row (p : Nonnegative D) (t : 5 ≤ (EPI.Mixed.numbers D).x)
    (h : SlowData D B z) (c : Two D actualOriginalFiniteMarkLabel B.b) :
    A.ellipticRow D B z := by
  obtain ⟨N,s,_⟩ := A.rigid_slow (on_smoothing H)
  exact ⟨N,elliptic_at_order a₀ n₀ p t h c N s⟩

include l in
theorem disk_from_two (p : Nonnegative D) (u : 5 ≤ (EPI.Mixed.numbers D).x)
    (a : 0 ≤ fastNeed D B z) (j : Joint.{u} D B z)
    (c : Two D actualOriginalFiniteMarkLabel B.b)
    (g : A.graphRestriction D B z Slots.positions)
    (k : fast.1 ≤ (EPI.Mixed.residual D B).1 ∧ slow.1 ≤ (EPI.Mixed.residual D B).1)
    (t : Target v (EPI.Mixed.residual D B) (fastNeed D B z) (slowNeed D B z)
      (pair (EPI.Mixed.residual D B) slow) ≤ max 0 (euler D)) :
    ExactOnDisk v D (lengthAt B z) :=
  disk_from_checks H a₀ l p.1 a j ⟨finite_row H a₀ n₀ p u j.2.1 c,g⟩ k t
end

section
/-! Use the twenty-digit certificate on every nonsplit row in either bounded strip. -/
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
include H a₀ n₀

omit H in
theorem bounded_rank (p : Nonnegative D) (o : Oriented D.2)
    (h : EPI.Elliptic.FiniteMark.Size D B.b)
    (j : Joint.{u} D B z) (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    TwoWeights.Branch.EllipticConclusion A.i N D A.C B.a B.b.toNat z :=
  elliptic_at_order a₀ n₀ p h.room_x j.2.1 (h.pass o) N r

include l in
theorem angular_bounded (p : Nonnegative D) (o : Oriented D.2)
    (h : Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2))
    (b : Effective.Ten.mean D.2 ≤ 2000000)
    (t : Trial j D B z x r) (e : Extra j x r)
    (g : A.graphRestriction D B z Slots.positions) :
    ExactOnDisk v D (lengthAt B z) := by
  have y := trial_size t h b
  exact disk_from_two H a₀ l n₀ p y.room_x t.fneed.1.le (t.joint o.1)
    (y.pass_cap o h) g t.degrees (model_target H t e h)

include l in
theorem absolute_bounded {c : Absolute.Zone} (p : Nonnegative D) (o : Oriented D.2)
    (h : Effective.Ten.Fixed D.2 D.1) (b : Effective.Ten.mean D.2 ≤ 2000000)
    (t : FixedTrial c D B z x r) (g : A.graphRestriction D B z Slots.positions) :
    ExactOnDisk v D (lengthAt B z) := by
  have y := fixed_size t h b
  exact disk_from_two H a₀ l n₀ p y.room_x t.fneed.1.le (t.joint o.1)
    (y.pass o) g t.degrees (t.direct h (on_surface H) (model_null_one H))
end

section
/-! The original smooth pair supplies a single nonsplit row valid for every admissible degree and all requested denominators. -/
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
include H a₀ n₀

theorem large_row (p : Nonnegative D) (o : Oriented D.2)
    (h : Twin.Range (capStrip D)) (A : MarkedRows v f s) :
    ∃ N : A.G.rows, A.G.cls N ≠ 0 ∧
      ∃ (B : Powers) (x : Site) (r : ℝ), Two D actualOriginalFiniteMarkLabel B.b ∧
      ∀ L : ℕ, ∃ z : ℚ, L < z.den ∧ Twin.Realized (EPI.Mixed.numbers D) B x r z ∧
        Joint.{u} D B z ∧ TwoWeights.Branch.EllipticConclusion A.i N D A.C B.a B.b.toNat z := by
  obtain ⟨N,b,_⟩ := A.rigid_slow (on_smoothing H)
  obtain ⟨B,x,r,k,q,_,_,_,w⟩ := h.certificate.{u} o
  refine ⟨N,b,B,x,r,k,fun L => ?_⟩
  obtain ⟨z,y,t,j⟩ := w L
  exact ⟨z,y,t,j,elliptic_at_order a₀ n₀ p q j.2.1 k N b⟩

theorem simultaneous_elliptic (A : MarkedRows v f s) :
    ∃ N : A.G.rows, A.nonsplit N ∧
      ∀ (D : Div) (B : Powers) (z : ℚ), Nonnegative D → 5 ≤ (EPI.Mixed.numbers D).x →
        SlowData D B z → Two D actualOriginalFiniteMarkLabel B.b →
        TwoWeights.Branch.EllipticConclusion A.i N D A.C B.a B.b.toNat z := by
  obtain ⟨N,b,_⟩ := A.rigid_slow (on_smoothing H)
  exact ⟨N,(A.nonsplit_iff _).mpr b,
    fun _ _ _ p q u k => elliptic_at_order a₀ n₀ p q u k N b⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm
