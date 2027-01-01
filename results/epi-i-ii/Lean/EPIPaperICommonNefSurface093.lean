import EPIPaperICommonNefLowerSurface093

/-! I, 9.2. A test on one sequence on any smooth integral projective surface. -/

namespace EPI.Incidence.Coble.GeometricNef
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
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

section
/-! I, 9.2. Nefness detected by one approximating sequence on any projective locally factorial surface. -/
variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2) {A : LineBundleClass X}
include d

theorem positive_effective_power (a : A.IsAmple) (p : 0 < realTest K D w A) :
    ∃ H : LineBundleClass X, H.IsAmple ∧ Additive.ofMul H ∈ X.effectiveClasses ∧
      0 < realTest K D w H := by
  obtain ⟨n,q,f,h⟩ := ample_power K a
  refine ⟨A^n,f,h,?_⟩
  have t := test_div_pow K D w d.le (A^n) A n
  rw [div_self',test_one K D w] at t
  rw [sub_eq_zero.mp t.symm]
  exact mul_pos (Nat.cast_pos.mpr q) p

/-- Proposition 9.2, conditions (1) to (3), on an integral projective
locally factorial surface. No rationality, smooth divisor, or
boundedness hypothesis occurs in the one-sequence test. -/
theorem one_sequence (a : A.IsAmple) (p : 0 < realTest K D w A) (s : realSquare K D w = 0) :
    (CurveNef (realTest K D w) ↔
      ∃ t B, Approaches K D w t B ∧ Subquadratic K t B) ∧
    (CurveNef (realTest K D w) ↔
      ∀ t B, Approaches K D w t B → Subquadratic K t B) := by
  obtain ⟨H,f,e,y⟩ := positive_effective_power K D w d a p
  have all : CurveNef (realTest K D w) →
      ∀ t B, Approaches K D w t B → Subquadratic K t B := by
    rintro h t B ⟨ht,b,_⟩
    exact subquadratic_of_nef K D w ht d.le e y h b s
  have some : (∀ t B, Approaches K D w t B → Subquadratic K t B) →
      ∃ t B, Approaches K D w t B ∧ Subquadratic K t B := by
    intro h
    have z := round_approaches K D w d (t:=fun j => (j:ℝ)) tendsto_natCast_atTop_atTop
    exact ⟨_,_,z,h _ _ z⟩
  have nef : (∃ t B, Approaches K D w t B ∧ Subquadratic K t B) →
      CurveNef (realTest K D w) := by
    rintro ⟨t,B,b,q⟩
    by_contra w₀
    obtain ⟨r,j,g⟩ := nonnef_growth K D w d f e y s w₀
    exact j.not_ge (ge_of_tendsto q (g t B b))
  exact ⟨⟨some ∘ all,nef⟩,⟨all,nef ∘ some⟩⟩
end

section
/-! I, 9.2. Bounded normalized dimensions without a nefness hypothesis. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (d : topologicalKrullDim X = 2)
  {A : LineBundleClass X} {P : LineBundleClass X → ℝ} {B : ℕ → LineBundleClass X}
include ht d

/-- An upper bound for the normalized dimensions even at non-nef
rays. It justifies using the ordinary real liminf. -/
theorem normalized_bounded (a : A.IsAmple) (ae : Additive.ofMul A ∈ X.effectiveClasses)
    (b : Tests K t B P) :
    ∃ M : ℝ, ∀ j, sectionsDim K (B j) / t j^2 ≤ M := by
  obtain ⟨L,c,_,q⟩ := effective_cost K d.le ae
  obtain ⟨r,u⟩ := gauge_growth K ht b L
  let m := cross K A A
  have p : 0 < m := by
    unfold m cross
    exact_mod_cast classIntersectionNumber_pos_of_isAmple K d a a
  let n := fun j => beyond (cross K (B j) A/m)
  have z := scaled_cost ht c (gauge K L A) (scaled_beyond ht (b A) m) u
  obtain ⟨M,hM⟩ := z.bddAbove_range
  refine ⟨M,fun j => le_trans ?_ (hM ⟨j,rfl⟩)⟩
  refine div_le_div_of_nonneg_right (restore_empty K d.le q (B j) (n j) ?_) (sq_nonneg _)
  apply ample_empty K d a
  suffices cross K (B j / A^n j) A < 0 by
    unfold cross at this
    exact_mod_cast this
  rw [cross_div K d.le,← zpow_natCast,cross_power K d.le,Int.cast_natCast]
  exact sub_neg.mpr ((div_lt_iff₀ p).mp (lt_beyond _))
end

section
/-! I, 9.2. Uniform numerical errors and a genuine real liminf. -/
variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)
variable {t : ℕ → ℝ} {B : ℕ → LineBundleClass X}

/-- Uniform boundedness of the error when tested against each fixed
integral divisor, allowing a test-dependent constant. -/
def BoundedNumericalError (t : ℕ → ℝ) (B : ℕ → LineBundleClass X) : Prop :=
  ∀ C, ∃ M : ℝ, ∀ᶠ j in atTop, |cross K (B j) C - t j * realTest K D w C| ≤ M

theorem bounded_test (s : realSquare K D w = 0) (h : BoundedNumericalError K D w t B) :
    ∃ M : ℝ, ∀ᶠ j in atTop, realTest K D w (B j) ≤ M := by
  choose M hm using fun i => h (D i)
  refine ⟨∑ i, |w i| * M i,?_⟩
  filter_upwards [eventually_all.mpr hm] with j p
  have z : realTest K D w (B j) =
      ∑ i, w i * (cross K (B j) (D i) - t j * realTest K D w (D i)) := by
    conv_lhs => rw [← sub_zero (realTest K D w _),← mul_zero (t j),← s]
    rw [realSquare,realTest,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [cross_symm K (D i) (B j)]
    ring
  rw [z]
  apply Finset.sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (p i) (abs_nonneg _)

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2) {A : LineBundleClass X}
include d

theorem strict_liminf (a : A.IsAmple) (p : 0 < realTest K D w A)
    (s : realSquare K D w = 0) (h : ¬ CurveNef (realTest K D w))
    (b : Approaches K D w t B) :
    0 < liminf (fun j => sectionsDim K (B j) / t j^2) atTop := by
  obtain ⟨H,f,e,y⟩ := positive_effective_power K D w d a p
  obtain ⟨r,q,g⟩ := nonnef_growth K D w d f e y s h
  obtain ⟨M,u⟩ := normalized_bounded K b.1 d f e b.2.1
  exact q.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop u) (g t B b))
end

section
/-! I, 9.2. The sequence test, both growth estimates, and the one-sided refinement. -/
variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)
variable [X.IsProjectiveOver K] [IsIntegral X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))] {A : LineBundleClass X}

/-- Proposition 9.2, the entire arbitrary-surface part. Numerical
convergence here is tested by all fixed integral classes and by the
quadratic form. The linear estimate is also valid under the weaker
one-sided bound in `linear_of_nef`. -/
theorem proposition_9_2_surface (a : A.IsAmple) (p : 0 < realTest K D w A)
    (s : realSquare K D w = 0) :
    (CurveNef (realTest K D w) ↔
      ∃ t B, Approaches K D w t B ∧ Subquadratic K t B) ∧
    (CurveNef (realTest K D w) ↔
      ∀ t B, Approaches K D w t B → Subquadratic K t B) ∧
    (CurveNef (realTest K D w) → ∀ t B, Approaches K D w t B →
      BoundedNumericalError K D w t B →
      ∃ M : ℝ, ∀ᶠ j in atTop, sectionsDim K (B j) ≤ M*t j) ∧
    (¬ CurveNef (realTest K D w) → ∀ t B, Approaches K D w t B →
      0 < liminf (fun j => sectionsDim K (B j) / t j^2) atTop) := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K))
  have d := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X ↘ Spec (.of K)) (n:=2)
  obtain ⟨u,v⟩ := one_sequence K D w d a p s
  refine ⟨u,v,?_,fun h _ _ b => strict_liminf K D w d a p s h b⟩
  intro h t B b z
  obtain ⟨H,_,e,y⟩ := positive_effective_power K D w d a p
  exact linear_of_nef K D w b.1 d.le e y h b.2.1 (bounded_test K D w s z)
end

end
end EPI.Incidence.Coble.GeometricNef
