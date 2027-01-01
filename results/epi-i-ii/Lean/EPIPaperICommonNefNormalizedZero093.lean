import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import EPIPaperICommonNefEulerEstimate093

/-! I, 9.2. The normalized error of a sequence tending to zero. -/

/-! I, 9.2. Rounding, linear and quadratic normalization. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
include ht

/-- Rounding along any real scale going to infinity. There is no
sign or rationality requirement on the coefficient. -/
theorem scaled_floor (r : ℝ) :
    Tendsto (fun j => (⌊r * t j⌋ : ℝ) / t j) atTop (𝓝 r) := by
  have q : Tendsto (fun j => r - 1/t j) atTop (𝓝 r) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=r)).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' q tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j p
    rw [le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']
    linarith only [Int.lt_floor_add_one (r*t j)]
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j p
    exact (div_le_iff₀ p).mpr (Int.floor_le _)

theorem linear_quadratic {f : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun j => f j/t j) atTop (𝓝 r)) :
    Tendsto (fun j => f j / (t j)^2) atTop (𝓝 0) := by
  simpa only [← div_mul_eq_div_div,← sq] using h.div_atTop ht

theorem constant_quadratic (r : ℝ) :
    Tendsto (fun j => r / (t j)^2) atTop (𝓝 0) :=
  linear_quadratic ht ((tendsto_const_nhds (x:=r)).div_atTop ht)

omit ht in
theorem product_quadratic {f g : ℕ → ℝ} {r s : ℝ}
    (h : Tendsto (fun j => f j / t j) atTop (𝓝 r))
    (a : Tendsto (fun j => g j / t j) atTop (𝓝 s)) :
    Tendsto (fun j => f j * g j / (t j)^2) atTop (𝓝 (r*s)) := by
  simpa only [div_mul_div_comm,← sq] using h.mul a

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Limits for the residual Euler defect. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {t a b c f : ℕ → ℝ} (ht : Tendsto t atTop atTop)
include ht

omit ht in
theorem quadratic_zero_of_bound
    (ha : Tendsto (fun j => a j / t j ^ 2) atTop (𝓝 0))
    (hb : ∀ᶠ j in atTop, |f j| ≤ a j) :
    Tendsto (fun j => f j / t j ^ 2) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    (Eventually.of_forall fun j => abs_nonneg _) ?_
  filter_upwards [hb] with j h
  simpa only [Function.comp_apply,abs_div,abs_of_nonneg (sq_nonneg (t j))]
    using div_le_div_of_nonneg_right h (sq_nonneg (t j))

/-- A pointwise estimate with a quadratic penalty on a single
intersection suffices when all normalized remainders vanish. -/
theorem defect_negligible {C : ℝ}
    (ha : Tendsto (fun j => a j / t j ^ 2) atTop (𝓝 0))
    (hb : Tendsto (fun j => b j / t j) atTop (𝓝 0))
    (hc : Tendsto (fun j => c j / t j ^ 2) atTop (𝓝 0))
    (u : ∀ j, |f j| ≤ 2 * a j + C + 2 * b j ^ 2 - c j) :
    Tendsto (fun j => f j / t j ^ 2) atTop (𝓝 0) := by
  apply quadratic_zero_of_bound _ (Eventually.of_forall u)
  have s := (((ha.const_mul 2).add (constant_quadratic ht C)).add
    ((hb.pow 2).const_mul 2)).sub hc
  simpa only [sub_div,add_div,mul_div_assoc,div_pow,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_add,sub_zero] using s

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Finitely many tests suffice for the lower-order error at zero. -/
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

variable {t : ℕ → ℝ} {B : ℕ → LineBundleClass X}

/-- Numerical convergence tested against integral classes. -/
def Tests (t : ℕ → ℝ) (B : ℕ → LineBundleClass X) (P : LineBundleClass X → ℝ) : Prop :=
  ∀ D, Tendsto (fun j => cross K (B j) D / t j) atTop (𝓝 (P D))

theorem cross_symm (A C : LineBundleClass X) : cross K A C = cross K C A := by
  unfold cross
  rw [classIntersectionNumber_comm]

theorem gauge_limit (ht : Tendsto t atTop atTop)
    {P : LineBundleClass X → ℝ} (h : Tests K t B P) (L : List (LineBundleClass X)) :
    Tendsto (fun j => gauge K L (B j) / t j ^ 2) atTop (𝓝 0) := by
  induction L with
  | nil => simp [gauge_nil]
  | cons D M ih =>
    have p := (linear_quadratic ht (h D)).abs
    rw [abs_zero] at p
    have r := p.add ih
    rw [zero_add] at r
    apply r.congr'
    refine Eventually.of_forall fun j => ?_
    dsimp only
    rw [gauge_cons,add_div,abs_div,abs_of_nonneg (sq_nonneg (t j)),cross_symm K (B j) D]

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2) {A : LineBundleClass X}
include d

theorem negligible_at_zero (a : A.IsAmple) (ae : Additive.ofMul A ∈ X.effectiveClasses)
    (ht : Tendsto t atTop atTop) (h : Tests K t B 0)
    (s : Tendsto (fun j => cross K (B j) (B j) / t j ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => eulerDefect K (B j) / t j ^ 2) atTop (𝓝 0) := by
  obtain ⟨L,C,v⟩ := defect_bound K d a ae
  exact defect_negligible ht (gauge_limit K ht h L) (h A) s (fun j => v (B j))

end
end EPI.Incidence.Coble.GeometricNef
