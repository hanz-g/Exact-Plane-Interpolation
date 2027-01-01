import EPIPaperICommonGermBothFiniteRanks
import EPIPaperICommonTwinSurface

/-! The same marked row on both caps and the bounded absolute strip. -/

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
/-! The geometrically realized finite test on the given disk, before the fast-curve comparison. -/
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

/-- All numerical conditions, the two slow ranks and the linked residual estimate
hold on this fixed marked surface. Only the comparison for the fast test is left. -/
structure AtContact (A : MarkedRows v f s) (N : A.G.rows) (D : Div)
    (B : Powers) (z : ℚ) : Prop where
  plane : Nonnegative D
  order : Oriented D.2
  shift : 5 ≤ (EPI.Mixed.numbers D).x
  two : Two D actualOriginalFiniteMarkLabel B.b
  tested : Joint.{u} D B z
  fastNeed_pos : 0 < fastNeed D B z
  fastNeed_lt : fastNeed D B z < B.a
  degrees : fast.1 ≤ (EPI.Mixed.residual D B).1 ∧ slow.1 ≤ (EPI.Mixed.residual D B).1
  slowRank : TwoWeights.Branch.EllipticConclusion A.i N D A.C B.a B.b.toNat z
  target : Target v (EPI.Mixed.residual D B) (fastNeed D B z) (slowNeed D B z)
    (pair (EPI.Mixed.residual D B) slow) ≤ max 0 (euler D)

variable {N : A.G.rows}

include H a₀ l in
theorem contact_exact (h : AtContact A N D B z) (g : A.graphRestriction D B z Slots.positions) :
    ExactOnDisk v D (lengthAt B z) :=
  disk_from_checks H a₀ l h.plane.1 h.fastNeed_pos.le h.tested ⟨⟨N,h.slowRank⟩,g⟩
    h.degrees h.target

include H a₀ n₀

theorem large_exact_data (p : Nonnegative D) (o : Oriented D.2)
    (h : Twin.Range (capStrip D))
    (c : Effective.Cone .large (Effective.Ten.mean D.2) (Effective.Ten.norm D.2))
    (b : A.G.cls N ≠ 0) :
    ∃ B : Powers, ∀ L : ℕ, ∃ z : ℚ, L < z.den ∧ AtContact A N D B z := by
  obtain ⟨B,x,r,k,q,_,_,_,w⟩ := h.certificate.{u} o
  refine ⟨B,fun L => ?_⟩
  obtain ⟨z,y,t,j⟩ := w L
  exact ⟨z,y,p,o,q,k,j,t.needs.1.1,t.needs.1.2,t.degrees,elliptic_at_order a₀ n₀ p q j.2.1 k N b,
    t.direct c (on_surface H) (model_null_one H)⟩

theorem bounded_exact_data (p : Nonnegative D) (o : Oriented D.2)
    (h : Band j (capStrip D))
    (c : Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2))
    (s : Effective.Ten.mean D.2 ≤ 2000000) (b : A.G.cls N ≠ 0) :
    ∃ B : Powers, ∀ L : ℕ, ∃ z : ℚ, L < z.den ∧ AtContact A N D B z := by
  obtain ⟨i,m,t⟩ := Strip.protect h (represents D)
  refine ⟨Strip.powers (EPI.Mixed.numbers D) i,fun L => ?_⟩
  obtain ⟨z,y,a⟩ := t L
  have r := trial a
  have d := trial_size r c s
  have k := r.joint.{u} o.1
  have t := d.pass_cap o c
  exact ⟨z,y,p,o,d.room_x,t,k,r.fneed.1,r.fneed.2,r.degrees,
    elliptic_at_order a₀ n₀ p d.room_x k.2.1 t N b,model_target H r m c⟩
end

section
/-! For each list choose one marking before the degree. The same nonsplit row then works at every scale of either strip. -/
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

variable {N : A.G.rows}

def AngularContacts (A : MarkedRows v f s) (N : A.G.rows) (q : TenOrders) :=
  ∃ σ : Equiv.Perm Ten, Oriented (signed q ∘ σ) ∧
    ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
      ∃ B : Powers, ∀ L : ℕ, ∃ z : ℚ, L < z.den ∧ AtContact A N (planeData (q ∘ σ) d) B z

def AbsoluteContacts (A : MarkedRows v f s) (N : A.G.rows) (q : TenOrders) (d : ℕ) :=
  ∃ σ : Equiv.Perm Ten, Oriented (signed q ∘ σ) ∧
    ∃ B : Powers, ∀ L : ℕ, ∃ z : ℚ, L < z.den ∧ AtContact A N (planeData (q ∘ σ) d) B z

theorem high_row (h : InCap j q) :
    ∃ k, InCap k q ∧ (2000000 < average q → k = .large) := by
  rcases le_or_gt (average q) 2000000 with a|a
  · exact ⟨j,h,fun y => False.elim (a.not_gt y)⟩
  refine ⟨.large,⟨h.1,h.2.1.trans ?_,fun _ => Or.inl (by linarith only [a])⟩,fun _ => rfl⟩
  cases j <;> norm_num [Row.rho]

include H a₀ n₀

theorem angular_contacts (b : A.G.cls N ≠ 0) (h : InCap j q) (n : Varied q) :
    AngularContacts A N q := by
  obtain ⟨k,p,t⟩ := high_row h
  obtain ⟨σ,o,c,v⟩ := angular_order p n
  refine ⟨σ,o,fun d u w => ?_⟩
  let D := planeData (q ∘ σ) d
  have l := nonnegative_plane (q ∘ σ) d
  have a : Effective.Ten.mean D.2 = average q :=
    (Effective.Ten.perm (signed q) σ).1.trans (actual_scale q).2.1
  rcases le_or_gt (average q) 2000000 with s|s
  · exact bounded_exact_data H a₀ n₀ l o (v d u w) c (a.trans_le s) b
  have e := t s
  subst k
  exact large_exact_data H a₀ n₀ l o ⟨v d u w,s.le.trans_eq a.symm⟩ c b

theorem absolute_contacts (b : A.G.cls N ≠ 0)
    (h : Effective.Ten.Fixed (signed q) d) (m : average q ≤ 2000000) (n : Varied q) :
    AbsoluteContacts A N q d := by
  have y : ∃ i k, signed q i ≠ signed q k := by simpa [signed,Varied] using n
  obtain ⟨σ,o,c⟩ := absolute_order y
  let D := planeData (q ∘ σ) d
  have k : Effective.Ten.Fixed D.2 D.1 := by
    change Effective.Ten.Fixed (signed q ∘ σ) ((d:ℤ):ℝ)
    rw [Int.cast_natCast]
    exact fixed_perm h σ
  have a : Effective.Ten.mean D.2 = average q :=
    (Effective.Ten.perm (signed q) σ).1.trans (actual_scale q).2.1
  have p := nonnegative_plane (q ∘ σ) d
  obtain ⟨_,B,x,f,t⟩ := fixed_choose.{u} k c o.1
  refine ⟨σ,o,B,fun L => ?_⟩
  obtain ⟨z,r,s,j⟩ := t L
  have u := fixed_size s k (a.trans_le m)
  exact ⟨z,r,p,o,u.room_x,u.pass o,j,s.fneed.1,s.fneed.2,s.degrees,
    bounded_rank a₀ n₀ p o u j N b,s.direct k (on_surface H) (model_null_one H)⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm
