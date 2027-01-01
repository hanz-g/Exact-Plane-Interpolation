import EPIPaperICommonNefEulerEstimate093
import EPIPaperICommonNefNormalizedEuler093
import EPIPaperICommonNefNormalizedZero093

/-! I, 9.2. Upper estimates for nef classes with a one-sided error condition. -/

/-! I, 9.2. Cost of any integral number of copies of a fixed effective divisor. -/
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

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X ≤ 2)
variable {A : LineBundleClass X} {c : ℝ} {L : List (LineBundleClass X)}
  (costH : ∀ B, sectionsDim K B ≤ sectionsDim K (B/A) + (gauge K L B + c))
include d costH

/-- An explicit telescoping bound retaining the intersections
between the components of different copies of the divisor. -/
theorem restore_copies (B : LineBundleClass X) (n : ℕ) :
    sectionsDim K B ≤ sectionsDim K (B/A^n) +
      n * (gauge K L B + c + n * gauge K L A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have q := costH (B/A^n)
    rw [← div_mul_eq_div_div,← pow_succ] at q
    have g := gauge_mul_power K L d B A (-(n:ℤ))
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,Int.cast_neg,Int.cast_natCast,
      abs_neg,abs_of_nonneg (Nat.cast_nonneg n)] at g
    rw [Nat.cast_succ]
    nlinarith only [q,g,ih,gauge_pos K L A,mul_nonneg (Nat.cast_nonneg n) (gauge_pos K L A)]

theorem restore_empty (B : LineBundleClass X) (n : ℕ)
    (h : betti K (B/A^n) 0 = 0) :
    sectionsDim K B ≤ n * (gauge K L B + c + n * gauge K L A) := by
  simpa only [show sectionsDim K (B/A^n) = 0 by simp [sectionsDim,h],zero_add]
    using restore_copies K d costH B n

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Nefness on integral curves forces emptiness at negative pairing. -/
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

variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)

/-- Numerical nefness tested on actual integral divisors. On a smooth
surface every prime divisor is Cartier. -/
def CurveNef (P : LineBundleClass X → ℝ) : Prop :=
  ∀ (I : X.IdealSheafData) (_ : IsIntegral I.subscheme) (c : I.IsEffectiveCartier),
    0 ≤ P (divisor c)

theorem test_one : realTest K D w 1 = 0 := by
  simp [realTest,cross,classIntersectionNumber_one_right]

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X ≤ 2)
include d

theorem test_mul (A B : LineBundleClass X) :
    realTest K D w (A*B) = realTest K D w A + realTest K D w B := by
  simp only [realTest,cross,classIntersectionNumber_mul_right K d,
    Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem test_div_pow (B A : LineBundleClass X) (n : ℕ) :
    realTest K D w (B/A^n) = realTest K D w B - n * realTest K D w A := by
  unfold realTest
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cross_symm K (D i) (B/A^n),cross_div K d,← zpow_natCast,cross_power K d,
    Int.cast_natCast,cross_symm K B (D i),cross_symm K A (D i)]
  ring

theorem nef_empty (h : CurveNef (realTest K D w)) {B : LineBundleClass X}
    (b : realTest K D w B < 0) : betti K B 0 = 0 := by
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  by_contra u
  apply b.not_ge
  refine induction_effective (fun T => 0 ≤ realTest K D w T) (test_one K D w).ge
    h ?_ (effective_of_sections K (Nat.pos_of_ne_zero u))
  intro A C x y
  rw [test_mul K D w d]
  exact add_nonneg x y

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Scaled restoring indices and costs including the two growth regimes. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {t x y : ℕ → ℝ} {a b : ℝ} (ht : Tendsto t atTop atTop)

/-- Positive integer guaranteed to overshoot even for signed inputs. -/
def beyond (u : ℝ) : ℕ := ⌊|u|⌋₊ + 1

theorem lt_beyond (u : ℝ) : u < (beyond u : ℝ) := by
  simpa only [beyond,Nat.cast_add,Nat.cast_one] using
    (le_abs_self u).trans_lt (Nat.lt_floor_add_one |u|)

include ht

theorem scaled_beyond (h : Tendsto (fun j => x j / t j) atTop (𝓝 a)) (b : ℝ) :
    Tendsto (fun j => (beyond (x j / b) : ℝ) / t j) atTop (𝓝 |a/b|) := by
  have g : Tendsto (fun j => |x j/b| / t j) atTop (𝓝 |a/b|) := by
    apply (h.div_const b).abs.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j p
    rw [div_right_comm,abs_div,abs_of_pos p]
  have q := g.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht)
  rw [add_zero] at q
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g q ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j p
    simp only [beyond,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (Nat.lt_floor_add_one _).le p.le
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j p
    rw [← add_div,beyond,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (add_le_add (Nat.floor_le (abs_nonneg _)) le_rfl) p.le

theorem scaled_cost (c d : ℝ)
    (h : Tendsto (fun j => x j / t j) atTop (𝓝 a))
    (g : Tendsto (fun j => y j / t j) atTop (𝓝 b)) :
    Tendsto (fun j => x j * (y j + c + x j*d) / t j^2) atTop (𝓝 (a*(b+a*d))) := by
  apply product_quadratic h
  have q := (g.add ((tendsto_const_nhds (x:=c)).div_atTop ht)).add (h.mul_const d)
  rw [add_zero] at q
  apply q.congr'
  filter_upwards with j
  rw [add_div,add_div,div_mul_eq_mul_div]

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Numerical convergence controls the cost and all fixed stripping depths. -/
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

variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)
variable {t : ℕ → ℝ} {B : ℕ → LineBundleClass X}

theorem gauge_growth (ht : Tendsto t atTop atTop) {P : LineBundleClass X → ℝ}
    (h : Tests K t B P) (L : List (LineBundleClass X)) :
    ∃ r : ℝ, Tendsto (fun j => gauge K L (B j)/t j) atTop (𝓝 r) := by
  induction L with
  | nil => exact ⟨0,by simp [gauge_nil]⟩
  | cons C L ih =>
    obtain ⟨r,q⟩ := ih
    refine ⟨|P C| + r,?_⟩
    apply ((h C).abs.add q).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j p
    rw [gauge_cons,add_div,abs_div,abs_of_pos p,cross_symm K (B j) C]

theorem test_limit (b : Tests K t B (realTest K D w)) :
    Tendsto (fun j => realTest K D w (B j) / t j) atTop (𝓝 (realSquare K D w)) := by
  apply (tendsto_finsetSum Finset.univ (fun i _ => (b (D i)).const_mul (w i))).congr'
  filter_upwards with j
  simp only [realTest,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [cross_symm K (B j) (D i)]

theorem linear_cost_bound (ht : Tendsto t atTop atTop)
    {P : LineBundleClass X → ℝ} (h : Tests K t B P)
    (L : List (LineBundleClass X)) (c : ℝ) (n : ℕ) (A : LineBundleClass X) :
    ∃ M : ℝ, ∀ᶠ j in atTop,
      n * (gauge K L (B j) + c + n * gauge K L A) ≤ M*t j := by
  obtain ⟨r,q⟩ := gauge_growth K ht h L
  have v := (q.add ((tendsto_const_nhds (x:=c+n*gauge K L A)).div_atTop ht)).const_mul (n:ℝ)
  obtain ⟨M,u⟩ := v.bddAbove_range
  refine ⟨M,?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j p
  rw [← div_le_iff₀ p,mul_div_assoc,add_assoc,add_div]
  exact u ⟨j,rfl⟩

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. At a nef ray the section estimate depends only on the pairing with the ray. -/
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

variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)
variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {B : ℕ → LineBundleClass X}
  [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X ≤ 2)
include ht d
variable {A : LineBundleClass X} (ae : Additive.ofMul A ∈ X.effectiveClasses)
  (p : 0 < realTest K D w A) (h : CurveNef (realTest K D w))
  (b : Tests K t B (realTest K D w))
include ae p h b

/-- A bound above on a *single* residual intersection suffices for
the linear estimate. Bounded errors in the numerical space imply it. -/
theorem linear_of_nef (e : ∃ M : ℝ, ∀ᶠ j in atTop, realTest K D w (B j) ≤ M) :
    ∃ M : ℝ, ∀ᶠ j in atTop, sectionsDim K (B j) ≤ M * t j := by
  obtain ⟨L,c,_,q⟩ := effective_cost K d ae
  obtain ⟨m,u⟩ := e
  let n := beyond (m/realTest K D w A)
  obtain ⟨M,v⟩ := linear_cost_bound K ht b L c n A
  refine ⟨M,?_⟩
  filter_upwards [u,v] with j x y
  refine (restore_empty K d q (B j) n ?_).trans y
  apply nef_empty K D w d h
  rw [test_div_pow K D w d]
  exact sub_neg.mpr (x.trans_lt ((div_lt_iff₀ p).mp (lt_beyond _)))

theorem subquadratic_of_nef (s : realSquare K D w = 0) :
    Tendsto (fun j => sectionsDim K (B j) / t j ^ 2) atTop (𝓝 0) := by
  obtain ⟨L,c,_,q⟩ := effective_cost K d ae
  obtain ⟨r,u⟩ := gauge_growth K ht b L
  let n := fun j => beyond (realTest K D w (B j)/realTest K D w A)
  have a := scaled_beyond ht (test_limit K D w b) (realTest K D w A)
  rw [s,zero_div,abs_zero] at a
  have z := scaled_cost ht c (gauge K L A) a u
  rw [zero_mul] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
  · exact Eventually.of_forall fun j => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  filter_upwards with j
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine restore_empty K d q (B j) (n j) ?_
  apply nef_empty K D w d h
  rw [test_div_pow K D w d]
  exact sub_neg.mpr ((div_lt_iff₀ p).mp (lt_beyond _))

end
end EPI.Incidence.Coble.GeometricNef
