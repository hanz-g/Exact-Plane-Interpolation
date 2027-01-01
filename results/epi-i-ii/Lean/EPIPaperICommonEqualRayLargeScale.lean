import EPIPaperICommonEqualRayFixedModel
import EPIPaperICommonAuxiliaryCapExactness

/-! I, §9 and Theorem B. One genus-two comparison suffices for qualitative and effective exactness at large scale, including the equal direction. -/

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
/-! I, §9 and the second row of Theorem B. The homogeneous orders admit the same shear test as the unequal orders starting at 60000, without the middle table. -/
variable {u : EPI.Moment.Rotation.Model d n}
open EPI.TenSmall EPI.Sextic EPI.Ten.Nagata
open GeometricNef EPI.Moment.Rotation
open EPI.FastChain (ShearTest)
variable {N : A.G.rows} {L : Type w} [Field L] {p : Ten → L × L}

theorem uniform_selection (h : 60000 ≤ n) (s₀ : EPI.Tail.Strip d n)
    (H : LocalModel e v f s P T) :
    ∃ u : EPI.Moment.Rotation.Model d n, Selected v d n u ∧
      FastData (system d n) (powers u) u.z := by
  have x := actual_equal_finite_x_ge_five (by omega : 8208 ≤ n) s₀
  obtain ⟨a,b,_,p,_,hs,hc⟩ := actual_uniform_choice_clean s₀ (by exact_mod_cast h)
  obtain ⟨u,rfl,rfl,y⟩ := EPI.Moment.Rotation.of_data p
  have q : EPI.Tail.Proposal d n u.a u.b u.z := ⟨u.parameters,y.1.window⟩
  obtain ⟨m,k⟩ := actual_uniform_rank_parameters q
  exact ⟨u,⟨x,Or.inl hs,hc,actual_uniform_residual_degree p,
    actual_uniform_local_target_budget H p m.contact⟩,k⟩

def Comparison (A : MarkedRows v f s) : Prop :=
  ∀ D B z, Contact B z → 0 ≤ fastNeed D B z →
    ShearTest.{u} D B z Slots.positions → TwoBounds A D B z

omit [CharZero K] [IsAlgClosed K] in
theorem of_graph (g : ∀ D B z, Contact B z → 0 ≤ fastNeed D B z →
    ShearTest.{u} D B z Slots.positions → A.graphRestriction D B z Slots.positions) :
    Comparison A := by
  intro D B z t h r
  obtain ⟨a,b⟩ := A.from_graph h r (g D B z t h r)
  exact ⟨a,b _ le_rfl⟩

include H a₀ l n₀ in
theorem tail (g : Comparison A) (h : 60000 ≤ n) (s₀ : EPI.Tail.Strip d n) :
    genericDim (EPI.TenSmall.orders n) (d+1) = (χ d n).toNat := by
  obtain ⟨t,b,f⟩ := uniform_selection h s₀ H
  have r := g _ _ _ f.contact f.loss.1 (EPI.FastChain.one_shear f)
  obtain ⟨p,k⟩ := EPI.Ten.very_general ℝ
  exact (at_minimum k d n).mp ((statement_eq k.inj d n).mp (at_order H a₀ l n₀ k b r))
end

section
/-! I, the whole effective open neighborhood from a single genus-two comparison. The boundary and equal direction use neither the finite homogeneous strip nor the small mixed cap. -/
variable {u : EPI.Moment.Rotation.Model d n}
open EPI.TenSmall EPI.Sextic EPI.Ten.Nagata
open GeometricNef EPI.Moment.Rotation
open EPI.FastChain (ShearTest)
variable {N : A.G.rows} {L : Type w} [Field L] {p : Ten → L × L}
include H a₀ l in
theorem mixed (h : FiniteContacts A N) (g : Comparison A) (j : Row) : MixedStrip j := by
  intro q b n d u w
  obtain ⟨σ,_,p⟩ := h.angular j q b n
  obtain ⟨B,f⟩ := p d u w
  obtain ⟨z,_,a⟩ := f 0
  have t := a.tested.2.1
  have k := a.fastNeed_pos.le
  have r := g _ _ _ t.contact k a.tested.shear
  have e := fast_on_row H a₀ l t.contact k r.pencils N
  exact upper_of_exact (A.target_contact N H.separate.1 H.separate.2
    a.plane.1 t a.degrees a.target a.slowRank e)

include H a₀ l n₀

theorem all_tail (g : Comparison A) (h : 60000 ≤ n) (d : ℕ) :
    Formula (EPI.TenSmall.orders n) d := by
  have f {d n : ℕ} (a : 60000 ≤ n) (b : EPI.Tail.Strip d n) := tail H a₀ l n₀ g a b
  have c := cofinal_of_ladder (ladder_of_tail 60000 (fun _ _ a b => (f a b).le))
  have e : genericDim (EPI.TenSmall.orders n) (d+1) = (χ d n).toNat := by
    by_cases s : EPI.Tail.Strip d n
    · exact f h s
    obtain ⟨v,g⟩ := EPI.Ten.very_general ℝ
    exact (g.minimum _ _).symm.trans (off_strip c g s)
  rw [χ_pospart,← EPI.TenSmall.length_eq] at e
  exact ⟨e,(genericDim_eq_iff _ _).mp e⟩

theorem entire_cap (m : FiniteContacts A N) (g : Comparison A) (b : InCap .large q)
    (d : ℕ) : Formula q d := by
  by_cases t : Varied q
  · exact (mixed H a₀ l m g .large).all_degrees b t d
  have c : q = EPI.TenSmall.orders (q 0) :=
    funext fun i => Classical.byContradiction fun h => t ⟨i,0,h⟩
  have z := ((cap_iff_pos b.1).mp b).2 rfl
  rw [c] at z ⊢
  apply all_tail H a₀ l n₀ g _ d
  have y : average (EPI.TenSmall.orders (q 0)) = (q 0:ℝ) := by
    simp [average,EPI.TenSmall.orders]
  rw [y] at z
  have : 500000 ≤ q 0 := by exact_mod_cast z
  omega

theorem large_exact (m : FiniteContacts A N) (g : Comparison A)
    (w : EPI.Ten.VeryGeneral p) (pos : ∀ i, 0 < q i) (h : angle q ≤ 0.0003)
    (size : 500000 ≤ average q ∨ 1600000 ≤ radius (realOrders q)) (d : ℕ) :
    Exact093 p q d :=
  exact093_of_formula (entire_cap H a₀ l n₀ m g (second_cap pos h size) d) w
end

section
/-! A single comparison on the fixed marked model implies Proposition 9.1, with no separately postulated homogeneous or mixed strip, and the effective second row for all integral orders. -/
variable {u : EPI.Moment.Rotation.Model d n}
open EPI.TenSmall EPI.Sextic EPI.Ten.Nagata
open GeometricNef EPI.Moment.Rotation
open EPI.FastChain (ShearTest)
variable {N : A.G.rows} {L : Type w} [Field L] {p : Ten → L × L}
open EPI.Quartet.Asymptotic Filter Topology

include H a₀ l n₀ in
theorem eventual (m : FiniteContacts A N) (g : Comparison A) : sequenceRank equalUnit := by
  intro n d r h k _
  have t := continuous_radius.continuousAt.tendsto.comp
    (k.sub (tendsto_const_nhds (x:=equalUnit)))
  rw [sub_self,show BiranII.radius (0 : Ten → ℝ) = 0 by simp [BiranII.radius]] at t
  filter_upwards [h.eventually (eventually_ge_atTop 1600000),
    t.eventually (gt_mem_nhds (show (0:ℝ) < 0.0003 by norm_num))] with i e a
  exact (entire_cap H a₀ l n₀ m g (second_cap (r i) (le_of_lt a) (.inr e)) (d i)).1.le

theorem one_comparison :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ A : MarkedRows v f s, Comparison A →
        sequenceRank equalUnit ∧
        ∀ {L : Type w} [Field L] {p : Ten → L × L}, EPI.Ten.VeryGeneral p →
          ∀ q, (∀ i, 0 < q i) → angle q ≤ 0.0003 →
            (500000 ≤ average q ∨ 1600000 ≤ radius (realOrders q)) →
              ∀ d, Exact093 p q d := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,_,_,h,A,_,_,l,_⟩ := effective_model (Marked.embed ℂ)
  obtain ⟨N,m⟩ := finite_contacts H h n A
  refine ⟨v,f,s,P,T,H,A,fun g => ⟨eventual H h l n m g,?_⟩⟩
  intro L _ p w q a b c d
  exact large_exact H h l n m g w a b c d
end

end
end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
