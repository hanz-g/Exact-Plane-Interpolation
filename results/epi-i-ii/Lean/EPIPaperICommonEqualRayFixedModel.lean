import EPIPaperIActualOriginalMiddleLocalPairExact
import EPIPaperIActualOriginalMiddleRosterDegreeComplete
import EPIPaperIActualOriginalUniformStripFiniteModels
import EPIPaperICommonGermOnlyFast
import EPIPaperICommonNefJetVerifiedRange

/-! I, A. The same marked model and one nonsplit row at all equal orders, and a reduction to two fast tests on the genus-two curve. -/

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
/-! I, §§11–12. One rotation model retains the finite determinant tests and the actual residual budget, also outside the uniform window. -/
abbrev system (d n : ℕ) : Div := (d,fun _ => n)
abbrev powers (u : EPI.Moment.Rotation.Model d n) : Powers := ⟨u.a,u.b⟩

structure Selected (v : Ten → Geometric K × Geometric K) (d n : ℕ)
    (u : EPI.Moment.Rotation.Model d n) : Prop where
  enough : 5 ≤ (EPI.Mixed.numbers (system d n)).x
  span : EPI.Tail.Span d n u.b ∨ EPI.Tail.ShortSpan d n u.b
  clean : EPI.Period.Clean EPI.Incidence.Marked.w d n u.b
  degree : 67 ≤ (actualTailResidual d n u.a u.b).1
  budget : Target v (EPI.Mixed.residual (system d n) (powers u))
    (fastNeed (system d n) (powers u) u.z) (slowNeed (system d n) (powers u) u.z)
    (pair (EPI.Mixed.residual (system d n) (powers u)) slow) ≤ max 0 (euler (system d n))

include H in
theorem select (h : 8208 ≤ n) (t : EPI.Tail.Strip d n) :
    ∃ u : EPI.Moment.Rotation.Model d n, Selected v d n u := by
  have x := actual_equal_finite_x_ge_five h t
  rcases lt_or_ge n 60000 with y|y
  · obtain ⟨u,_,p,hs,hc,l,hD⟩ := actual_middle_degree_selected_model d n (by omega) y t
    have k : 67 ≤ (actualTailResidual d n u.a u.b).1 := by omega
    exact ⟨u,x,Or.inr hs,hc,k,actual_middle_local_target_budget H p k l.contact⟩
  obtain ⟨a,b,_,p,_,hs,hc⟩ := actual_uniform_choice_clean t (by exact_mod_cast y)
  obtain ⟨u,rfl,rfl,_⟩ := EPI.Moment.Rotation.of_data p
  exact ⟨u,x,Or.inl hs,hc,actual_uniform_residual_degree p,
    actual_uniform_local_target_budget H p (actual_uniform_contact u.parameters)⟩
end

section
/-! The homogeneous determinants give both ranks on every nonsplit row of the actual elliptic curve. No fast-rank assumption is used. -/
open EPI.Elliptic.Scalar TwoWeights.Branch
open EPI.Elliptic.Binary
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
attribute [local instance] discreteK discreteK'

omit [CharZero K] [IsAlgClosed K] in
theorem rank_on_row {M : ℝ} (q : Nonnegative D) (rd : RangeData D M B.a B.b.toNat z)
    (x : 5 ≤ (EPI.Mixed.numbers D).x) (o : EPI.Elliptic.Both D B.a (B.b.toNat-1) z)
    (t : A.SingleModel D) (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    EllipticConclusion A.i N D A.C B.a B.b.toNat z := by
  obtain ⟨c,n,k,b,F,f₀,f₁,S,s₀,s₁,u,t,g₀,g₁⟩ := A.finite_both_periods rd x t
  have y : RangeData D M B.a (n+1) z := by rw [← k]; exact rd
  have p := y.profile.squares
  have w : Balanced (n+1) (((n+1:ℕ):ℤ)-2*(EPI.Mixed.numbers D).x)
      (EPI.Elliptic.higher B.a (EPI.Mixed.numbers D).x n z) := by
    simpa only [Nat.cast_add_one] using p.large
  have hn : 0 < n := by have := (y.powers (by omega)).2; omega
  rw [k, Nat.add_sub_cancel] at o
  have a := scalar_vanish u p.small hn (o.units y.profile hn (u.data n)).1
  have b' : Vanishing t (n+1) (EPI.Elliptic.higher B.a (EPI.Mixed.numbers D).x n z) := by
    apply scalar_vanish t w (by omega)
    simpa only [large,UnitTest,Torus.data,Nat.cast_add_one] using
      (o.units y.profile hn (t.data n)).2
  have t₀ := A.finite_test q (by omega) c b (A.finite_from_cubic q x c b g₀ p.small) a p.small
  have t₁ := A.finite_test q (by omega) c b (A.finite_from_cubic q x c b g₁ w) b' w
  rw [k]
  exact A.three_lines q (A.neq_of_test q (by omega) c p.small t₀) y c t₀ t₁ N r

variable {u : EPI.Moment.Rotation.Model d n}

include a₀ n₀ in
theorem Selected.slow_all (h : Selected v d n u) (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    EllipticConclusion A.i N (system d n) A.C (powers u).a (powers u).b.toNat u.z := by
  have p : Nonnegative (system d n) :=
    ⟨Int.natCast_nonneg _,fun _ => Int.natCast_nonneg _⟩
  obtain ⟨rd,B⟩ := actual_parameters_finite_determinants u.parameters h.span h.clean
  have x := h.enough
  have e := (A.labelled_on_full_pair n₀ a₀ (system d n) p (by omega)).forget
  exact rank_on_row (A:=A) (D:=system d n) (B:=powers u) (z:=u.z)
    p rd x B e N r
end

section
/-! For the homogeneous system the pencil argument uses just contact and a nonnegative loss. A nonconstant marking, a full open strip and a strict deficit are all unnecessary. -/
variable {u : EPI.Moment.Rotation.Model d n}

def Pencils (A : MarkedRows v f s) (D : Div) (B : Powers) (z : ℚ) : Prop :=
  A.firstAux D B z ∧ ∀ j ≤ (fastNeed D B z).toNat, A.onePole D B z j

include H a₀ l in
theorem fast_on_row (t : Contact B z) (b : 0 ≤ fastNeed D B z) (g : Pencils A D B z)
    (N : A.G.rows) : A.smallFastTest N D B z := by
  let _ := Deform.geometric_charZero K
  obtain ⟨_,_,_,_,_,_,_,_,_,_,o,_,_,_,r,_⟩ := a₀
  apply A.small_at_contact N H.separate.1 H.fast_prime H.single.cross t b
  exact A.pencils_at_contact l t _ (A.independent_at_contact o r.pair t g.1 _
    (g.2 _ (min_le_right _ _)))

omit [CharZero K] [IsAlgClosed K] in
theorem Selected.degrees (h : Selected v d n u) :
    fast.1 ≤ (EPI.Mixed.residual (system d n) (powers u)).1 ∧
    slow.1 ≤ (EPI.Mixed.residual (system d n) (powers u)).1 := by
  have q : EPI.Mixed.residual (system d n) (powers u) = actualTailResidual d n u.a u.b :=
    actual_uniform_residual_eq d n (actual_uniform_contact u.parameters)
  rw [q]
  exact ⟨h.degree,(show slow.1 ≤ 67 by decide).trans h.degree⟩

include H a₀ n₀ l in
theorem disk (h : Selected v d n u) (N : A.G.rows) (r : A.G.cls N ≠ 0)
    (g : Pencils A (system d n) (powers u) u.z) :
    ExactOnDisk v (system d n) (lengthAt (powers u) u.z) := by
  have b : SlowData (system d n) (powers u) u.z := actual_parameters_slow_data u.parameters
  have a : 0 ≤ fastNeed (system d n) (powers u) u.z :=
    (actual_parameters_fast_bounds u.parameters).1
  exact A.target_contact N H.separate.1 H.separate.2 (Int.natCast_nonneg d)
    b h.degrees h.budget (Selected.slow_all a₀ n₀ h N r) (fast_on_row H a₀ l b.contact a g N)
end

section
/-! I, Theorem A, the actual homogeneous system on the blow-up. It suffices to check one maximal pole size in addition to the test with no pole. -/
variable {u : EPI.Moment.Rotation.Model d n}
open EPI.TenSmall EPI.Sextic EPI.Ten.Nagata
open GeometricNef EPI.Moment.Rotation

def TwoBounds (A : MarkedRows v f s) (D : Div) (B : Powers) (z : ℚ) : Prop :=
  A.firstAux D B z ∧ A.onePole D B z (fastNeed D B z).toNat

omit [CharZero K] [IsAlgClosed K] in
theorem TwoBounds.pencils (t : TwoBounds A D B z) : Pencils A D B z := by
  obtain ⟨a,q,p,c,b,r,h⟩ := t
  exact ⟨a,fun j l => ⟨q,p,c,b,(Nat.add_le_add_left l b).trans r,h⟩⟩

variable {L : Type w} [Field L] {p : Ten → L × L}

include H a₀ n₀ l in
theorem at_order (g : EPI.Ten.VeryGeneral p) (h : Selected v d n u)
    (t : TwoBounds A (system d n) (powers u) u.z) : TheoremOneOneAt p d n := by
  obtain ⟨N,r,_⟩ := A.rigid_slow (on_smoothing H)
  have b := disk H a₀ l n₀ h N r t.pencils
  apply (statement_eq g.inj d n).mpr
  apply (at_minimum g d n).mpr
  rw [χ_pospart,← EPI.TenSmall.length_eq]
  exact (exact_formula (v:=v) (q:=EPI.TenSmall.orders n) (d:=d) (σ:=Equiv.refl Ten) b).1

def Tested (A : MarkedRows v f s) :=
  ∀ d n : ℕ, 8208 ≤ n → EPI.Tail.Strip d n →
    ∃ u : EPI.Moment.Rotation.Model d n, Selected v d n u ∧
      TwoBounds A (system d n) (powers u) u.z

include H a₀ l n₀ in
theorem theorem_A (t : Tested A) (g : EPI.Ten.VeryGeneral p) : TheoremOneOne p := by
  apply (statement_strip g).mpr
  intro d n r h
  obtain ⟨u,a,b⟩ := t d n r h
  exact at_order H a₀ l n₀ g a b
end

section
/-! I, Theorem A. The marked geometry and the nonzero row are chosen once, before d and m. The homogeneous slow test is unconditional on all selected orders. -/
variable {u : EPI.Moment.Rotation.Model d n}
open EPI.TenSmall EPI.Sextic EPI.Ten.Nagata
open GeometricNef EPI.Moment.Rotation

theorem fixed_model (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ AlgebraicMarking e v y W ∧
        FullPair (s:=s) (μ:=μ) P V W ∧
        ∃ A : MarkedRows v f s, A.fixedFast ∧ ∃ N : A.G.rows, A.G.cls N ≠ 0 ∧
          (∀ d n : ℕ, 8208 ≤ n → EPI.Tail.Strip d n →
            ∃ u : EPI.Moment.Rotation.Model d n, Selected v d n u ∧
              TwoWeights.Branch.EllipticConclusion A.i N (system d n) A.C
                (powers u).a (powers u).b.toNat u.z) ∧
          (Tested A → ∀ {L : Type w} [Field L] {p : Ten → L × L},
            EPI.Ten.VeryGeneral p → TheoremOneOne p) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,_,_,l,_⟩ := effective_model e
  obtain ⟨N,r,_⟩ := A.rigid_slow (on_smoothing H)
  refine ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,l,N,r,?_,fun k _ _ _ => theorem_A H h l n k⟩
  intro d j b x
  obtain ⟨u,q⟩ := select H b x
  exact ⟨u,q,Selected.slow_all h n q N r⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
