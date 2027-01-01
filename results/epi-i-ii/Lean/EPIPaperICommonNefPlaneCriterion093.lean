import EPIPaperICommonNefPlaneConstruction093
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-! I, 9.2. The fourth criterion and closure for any number of points. -/

namespace EPI.Incidence.Coble.GeometricNef.Points
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
open Filter Topology
open EPI.Directional EPI.Quartet.Asymptotic BiranII
open scoped Classical
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

section
/-! I, 9.2. The unit boundary ray has positive intersection with every ample class. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X)
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
include dim
variable {A : LineBundleClass X}

theorem line_nontrivial : Additive.ofMul (signedClass Y 1 0) ≠ 0 := by
  intro h
  have e : signedClass Y 1 0 = 1 := congrArg Additive.toMul h
  have q := pairing_int Y dim.le 1 1 0 0
  rw [e, classIntersectionNumber_one_left] at q
  simp at q

theorem line_positive (ha : A.IsAmple) : 0 < cross K (signedClass Y 1 0) A := by
  have e : Additive.ofMul (signedClass Y 1 0) ∈ X.effectiveClasses :=
    effective_of_sections K Y.line_section
  have h := classIntersectionNumber_pos_of_mem_effectiveClasses K dim e (line_nontrivial Y dim) ha
  exact Int.cast_pos.mpr h

theorem positive_test (w : ι → ℝ) (q : ∑ i, w i ^ 2 = 1) (ha : A.IsAmple) :
    0 < realTest K (axes Y) (weights w) A := by
  have h := line_positive Y dim ha
  have p : 0 < cross K A A :=
    Int.cast_pos.mpr (classIntersectionNumber_pos_of_isAmple K dim ha ha)
  obtain ⟨d,b,rfl⟩ := signed_surj Y A
  rw [test_signed Y w dim.le]
  rw [pairing_real Y dim.le] at p h
  simp only [Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero,
    Int.cast_one,one_mul,sub_zero] at h
  simp only [← sq] at p
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => (b i:ℝ))
  rw [q,one_mul] at c
  by_contra! bad
  have bnd := pow_le_pow_left₀ h.le (sub_nonpos.mp bad) 2
  linarith
end

section
/-! I, 9.2. Convergence against every signed divisor under outward rounding. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X) {w : ι → ℝ}
  (u : ∀ i, 0 ≤ w i) (q : ∑ i, w i ^ 2 = 1)
include u

omit [Fintype ι] in
theorem outward_limit (i : ι) :
    Tendsto (fun t : ℕ => (outward w t i:ℝ) / t) atTop (𝓝 (w i)) := by
  have b : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply bounded_change b (tendsto_const_nhds (x:=w i)) 2
  filter_upwards [b.eventually (eventually_gt_atTop 0)] with t a
  change 0 < (t:ℝ) at a
  obtain ⟨l,r⟩ := outward_lt u t i
  rw [abs_le,← neg_div]
  constructor <;> field_simp <;> linarith

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X ≤ 2)
include dim

theorem outward_tests :
    Tests K (fun t : ℕ => (t:ℝ)) (fun t => system (marksOf Y) t (outward w t))
      (realTest K (axes Y) (weights w)) := by
  intro A
  obtain ⟨d,b,rfl⟩ := signed_surj Y A
  rw [test_signed Y w dim]
  refine Tendsto.congr' ?_ (tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ =>
    (outward_limit u i).mul_const (b i:ℝ)))
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e : (t:ℝ) ≠ 0 := by positivity
  rw [system_eq,pairing_real Y dim]
  simp only [Int.cast_natCast,sub_div,Finset.sum_div]
  congr 1
  · field_simp
  · apply Finset.sum_congr rfl
    intro i _
    ring
end

section
/-! I, 9.2. The square limit and the easy direction for all t. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X) {w : ι → ℝ}
  (u : ∀ i, 0 ≤ w i) (q : ∑ i, w i ^ 2 = 1)
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X ≤ 2)
include dim
include u q

theorem outward_sequence :
    Approaches K (axes Y) (weights w) (fun t : ℕ => (t:ℝ))
      (fun t => system (marksOf Y) t (outward w t)) := by
  refine ⟨tendsto_natCast_atTop_atTop, outward_tests Y u dim, ?_⟩
  rw [test_square Y w dim q, ← sub_self (1:ℝ)]
  conv_rhs => arg 1; rhs; rw [← q]
  refine Tendsto.congr' ?_ (tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ =>
    (outward_limit u i).pow 2))
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e : (t:ℝ) ≠ 0 := by positivity
  rw [system_eq,pairing_real Y dim]
  simp only [Int.cast_natCast,sub_div,Finset.sum_div,div_pow,← sq]
  rw [div_self (pow_ne_zero 2 e)]

theorem empty_of_curve_nef (h : CurveNef (realTest K (axes Y) (weights w))) (t : ℕ) :
    betti K (system (marksOf Y) t (outward w t)) 0 = 0 := by
  apply nef_empty K (axes Y) (weights w) dim h
  rw [system_eq,test_signed Y w dim]
  push_cast
  linarith only [outward_product u q t]
end

section
/-! I, 9.2. Empty systems at arbitrarily large orders detect nefness without a dimension hypothesis. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X) {w : ι → ℝ}
  (u : ∀ i, 0 ≤ w i) (q : ∑ i, w i ^ 2 = 1)
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
include dim
include u q

theorem curve_nef_iff :
    CurveNef (realTest K (axes Y) (weights w)) ↔ EmptyTests K (marksOf Y) w := by
  refine ⟨fun h M => ⟨M,le_rfl,empty_of_curve_nef Y u q dim.le h M⟩, fun h => ?_⟩
  by_contra b
  obtain ⟨A,a⟩ := Scheme.IsProjectiveOver.exists_isAmple K X
  obtain ⟨H,f,e,y⟩ := positive_effective_power K (axes Y) (weights w) dim a
    (positive_test Y dim w q a)
  obtain ⟨r,p,g⟩ := nonnef_growth K (axes Y) (weights w) dim f e y (test_square Y w dim.le q) b
  obtain ⟨M,hM⟩ := eventually_atTop.1 (g _ _ (outward_sequence Y u q dim.le))
  obtain ⟨t,ht,z⟩ := h M
  have h₁ := hM t ht
  exact p.not_ge (by simpa only [sectionsDim,z,Nat.cast_zero,zero_div] using h₁)

omit u q in
theorem effective_test (h : CurveNef (realTest K (axes Y) (weights w))) :
    Nef K (marksOf Y) w := by
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  intro I c
  rw [← test_eq_along]
  refine induction_effective (fun B => 0 ≤ realTest K (axes Y) (weights w) B)
    (test_one K _ _).ge h ?_ (Scheme.ofMul_inv_mk_toInvertibleSheaf_mem_effectiveClasses c)
  intro A C x y
  rw [test_mul K _ _ dim.le]
  exact add_nonneg x y

theorem point_tests :
    Nef K (marksOf Y) w ↔ EmptyTests K (marksOf Y) w := by
  rw [← curve_nef_iff Y u q dim]
  refine ⟨fun h I _ c => ?_,effective_test Y dim⟩
  rw [test_eq_along]
  exact h I c
end

section
/-! I, 9.2. The closure of any asymptotically exact open cone is nef. -/
variable {K} {ι : Type*} [Fintype ι] (Y : PlaneData K ι X) {w : ι → ℝ}
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
include dim

theorem cone_closure {U : Set (ι → ℝ)} (h : ExactCone K (marksOf Y) U)
    (a : w ∈ closure U) : Nef K (marksOf Y) w := by
  refine closure_minimal (t:={v | Nef K (marksOf Y) v}) ?_ (closed K (marksOf Y)) a
  intro v l
  have e := h.1.1 l
  exact (point_tests Y (fun i => (e.1 i).le) ((sphere_equiv v).mp e.2) dim).mpr (h.tests l)

theorem criterion_and_closure :
    (∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i ^ 2) = 1 →
      (Nef K (marksOf Y) w ↔ EmptyTests K (marksOf Y) w)) ∧
    (∀ U, ExactCone K (marksOf Y) U → ∀ w ∈ closure U, Nef K (marksOf Y) w) :=
  ⟨fun _ u q => point_tests Y u q dim,fun _ h _ a => cone_closure Y dim h a⟩
end

end
end EPI.Incidence.Coble.GeometricNef.Points
