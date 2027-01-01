import EPIPaperICommonGermRegularComparison
import EPIPaperICommonApplicationTwoChecks

/-! The same marked smoothing for the larger angular caps and the fixed absolute bound. -/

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
/-! On a fixed geometric pair the local checks give sharpness on one actual disk. -/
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
include H a₀ l

theorem disk_from_checks (d : 0 ≤ D.1) (a : 0 ≤ fastNeed D B z)
    (j : Joint.{u} D B z) (y : A.twoChecks D B z)
    (k : fast.1 ≤ (EPI.Mixed.residual D B).1 ∧ slow.1 ≤ (EPI.Mixed.residual D B).1)
    (t : Target v (EPI.Mixed.residual D B) (fastNeed D B z) (slowNeed D B z)
      (pair (EPI.Mixed.residual D B) slow) ≤ max 0 (euler D)) :
    ExactOnDisk v D (lengthAt B z) := by
  obtain ⟨⟨N,hN⟩,g⟩ := y
  have b := j.2.1
  exact A.target_contact N H.separate.1 H.separate.2 d b k t hN
    (graph_for_each_slow_row H a₀ l b.contact a j g N)
end

section
/-! Every mixed-order application in the two closed caps follows from one slow row and one graph per trial. -/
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
include H a₀ l

theorem cap_strip_of_checks (g : A.capChecks j) : MixedStrip j := by
  intro q h n d u w
  obtain ⟨σ,o,c,b⟩ := h.labels n
  let D := planeData (q ∘ σ) d
  have p := nonnegative_plane (q ∘ σ) d
  obtain ⟨i,m,r⟩ := Strip.protect (b d u w) (represents D)
  let y := capStrip D
  obtain ⟨N,y₀⟩ := g D p o (b d u w) c (Strip.powers (EPI.Mixed.numbers D) i)
    (y.site i) (y.f i)
  obtain ⟨z,t,a⟩ := r N
  have s := trial a
  have k := s.joint.{u} o
  exact upper_of_exact (disk_from_checks H a₀ l p.1 s.fneed.1.le k (y₀ z t s m k) s.degrees
    (model_target H s m c))

theorem reduced_of_checks (g : A.absoluteChecks)
    (h : Effective.Ten.Fixed (signed q) d) (n : Varied q) : Formula q d := by
  have y : ∃ i k, signed q i ≠ signed q k := by simpa [signed,Varied] using n
  obtain ⟨σ,c,b⟩ := fixed_order y
  let D := planeData (q ∘ σ) d
  have k : Effective.Ten.Fixed D.2 D.1 := by
    change Effective.Ten.Fixed (signed q ∘ σ) ((d:ℤ):ℝ)
    rw [Int.cast_natCast]
    exact fixed_perm h σ
  have p := nonnegative_plane (q ∘ σ) d
  obtain ⟨a,B,x,f,t⟩ := fixed_choose.{u} k b c
  obtain ⟨N,y⟩ := g D p k b c a B x f
  obtain ⟨z,r,s,j⟩ := t N
  exact exact_formula (disk_from_checks H a₀ l p.1 s.fneed.1.le j (y z r s j) s.degrees
    (s.direct k (on_surface H) (model_null_one H)))
end

section
/-! Both closed angular tests and the fixed absolute strip, with a separate center input. -/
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
include H a₀ l

theorem effective_formula (g : A.capChecks j)
    (b : EPI.Ten.Nagata.StripUpper) (k : InCap j q) (d : ℕ) : Formula q d :=
  (cap_strip_of_checks H a₀ l g).complete (EPI.Ten.Nagata.strip_iff_all.mp b) k d

theorem fixed_mixed_of_checks (g : A.absoluteChecks) (s : MixedStrip .large) (n : Varied q)
    (r : 500000 ≤ d) (b : gap q d ≤ 0.0816) : Formula q d := by
  rcases Nat.eq_zero_or_pos (genericDim q (d+1)) with y|y
  · exact formula_of_empty y
  exact reduced_of_checks H a₀ l g (s.fixed y r b) n

theorem fixed_formula (g : A.absoluteChecks) (s : A.capChecks .large)
    (k : EPI.Ten.Nagata.StripUpper) (r : 500000 ≤ d) (b : gap q d ≤ 0.0816) :
    Formula q d := by
  by_cases n : Varied q
  · exact fixed_mixed_of_checks H a₀ l g (cap_strip_of_checks H a₀ l s) n r b
  exact homogeneous_formula k n d
end

section
/-! One smoothing works for both angular radii and the fixed absolute bound with no assumptions on residual regularity. -/
open BiranII EPI.Mixed.Effective EPI.Quartet.Criteria

theorem effective_model (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V P y W ∧ AlgebraicMarking e v y W ∧
      FullPair (s:=s) (μ:=μ) P V W ∧
      ∃ A : MarkedRows v f s, A.ellipticStatement ∧ A.slowMatches ∧ A.fixedFast ∧
        (∃ N : A.G.rows, A.nonsplit N) ∧
        (∀ j, A.capChecks j → MixedStrip j) ∧
        (A.absoluteChecks → MixedStrip .large → ∀ q, Varied q →
          ∀ d : ℕ, 500000 ≤ d → gap q d ≤ 0.0816 → Formula q d) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,a,d,m,_⟩ := regular_model_to_section_nine.{u,u} e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,q,a,d,m,
    fun _ => cap_strip_of_checks H h d,
    fun g b _ r _ => fixed_mixed_of_checks H h d g b r⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm
