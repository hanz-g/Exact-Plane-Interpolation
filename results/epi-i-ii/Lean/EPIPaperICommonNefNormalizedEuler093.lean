import EPIPaperICommonNefNormalizedZero093

/-! I, 9.2. The Euler asymptotic for every numerically converging sequence. -/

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
/-! I, 9.2. Representing numerical rays without prescribing a lattice basis. -/
variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)

/-- A real numerical class is represented by any finite real combination
of integral classes. Evaluation uses only the surface intersection form. -/
def realTest (B : LineBundleClass X) : ℝ := ∑ i, w i * cross K (D i) B

def realSquare : ℝ := ∑ i, w i * realTest K D w (D i)

def integralRound (u : ℝ) : LineBundleClass X := ∏ i, (D i) ^ ⌊w i * u⌋

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X ≤ 2)
include d

theorem round_cross (u : ℝ) (C : LineBundleClass X) :
    cross K (integralRound D w u) C =
      ∑ i, (⌊w i*u⌋ : ℝ) * cross K (D i) C := by
  classical
  unfold integralRound cross
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [classIntersectionNumber_one_left]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,classIntersectionNumber_mul_left K d,
      classIntersectionNumber_zpow_left K d,Int.cast_add,Int.cast_mul,ih]

theorem round_defect (u : ℝ) :
    eulerDefect K (integralRound D w u) = ∑ i, (⌊w i*u⌋ : ℝ) * eulerDefect K (D i) := by
  classical
  unfold integralRound
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [eulerDefect]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,defect_mul K d,defect_power K d,ih]
end

section
/-! I, 9.2. Normalized intersections of rounded real classes and arbitrary approximants. -/
variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)
variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {B : ℕ → LineBundleClass X}
  [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X ≤ 2)
include ht d

theorem tests_round :
    Tests K t (fun j => integralRound D w (t j)) (realTest K D w) := by
  intro C
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (scaled_floor ht (w i)).mul_const (cross K (D i) C))
  apply h.congr'
  filter_upwards with j
  rw [round_cross K D w d]
  simp only [div_eq_mul_inv,Finset.sum_mul,mul_right_comm _ (t j)⁻¹]

theorem defect_round :
    Tendsto (fun j => eulerDefect K (integralRound D w (t j)) / t j ^ 2) atTop (𝓝 0) := by
  apply linear_quadratic ht (r:=∑ i, w i * eulerDefect K (D i))
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (scaled_floor ht (w i)).mul_const (eulerDefect K (D i)))
  apply h.congr'
  filter_upwards with j
  rw [round_defect K D w d]
  simp only [div_eq_mul_inv,Finset.sum_mul,mul_right_comm _ (t j)⁻¹]

theorem mixed_round (b : Tests K t B (realTest K D w)) :
    Tendsto (fun j => cross K (integralRound D w (t j)) (B j) / t j ^ 2)
      atTop (𝓝 (realSquare K D w)) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    product_quadratic (scaled_floor ht (w i)) (b (D i)))
  apply h.congr'
  filter_upwards with j
  rw [round_cross K D w d]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [cross_symm K (B j) (D i)]
end

section
/-! I, 9.2. Polarizing the numerical remainder. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X ≤ 2)
include d

theorem cross_mul (B C R : LineBundleClass X) :
    cross K (B*C) R = cross K B R + cross K C R := by
  simp only [cross,classIntersectionNumber_mul_left K d,Int.cast_add]

theorem cross_power (B C : LineBundleClass X) (m : ℤ) :
    cross K (B^m) C = m * cross K B C := by
  simp only [cross,classIntersectionNumber_zpow_left K d,Int.cast_mul]

theorem cross_div (B C R : LineBundleClass X) :
    cross K (B/C) R = cross K B R - cross K C R := by
  simp only [cross,div_eq_mul_inv,classIntersectionNumber_mul_left K d,
    classIntersectionNumber_inv_left K d,Int.cast_add,Int.cast_neg,sub_eq_add_neg]

theorem square_div (B C : LineBundleClass X) :
    cross K (B/C) (B/C) =
      cross K B B - 2*cross K C B + cross K C C := by
  rw [cross_div K d,cross_symm K B (B/C),cross_symm K C (B/C),cross_div K d,
    cross_div K d,cross_symm K B C]
  ring
end

section
/-! I, 9.2. Every approximating sequence differs from rounding by a numerically small error. -/
variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)
variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {B : ℕ → LineBundleClass X}
  [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X ≤ 2)
include ht d

theorem tests_remainder (b : Tests K t B (realTest K D w)) :
    Tests K t (fun j => B j / integralRound D w (t j)) 0 := by
  intro C
  have r := (b C).sub (tests_round K D w ht d C)
  rw [sub_self] at r
  apply r.congr'
  filter_upwards with j
  rw [cross_div K d,sub_div]

theorem square_remainder (b : Tests K t B (realTest K D w))
    (s : Tendsto (fun j => cross K (B j) (B j) / t j ^ 2) atTop (𝓝 (realSquare K D w))) :
    Tendsto (fun j => cross K (B j / integralRound D w (t j))
      (B j / integralRound D w (t j)) / t j ^ 2) atTop (𝓝 0) := by
  have v := mixed_round K D w ht d b
  have u := mixed_round K D w ht d (tests_round K D w ht d)
  have q := (s.sub (v.const_mul 2)).add u
  rw [show realSquare K D w - 2*realSquare K D w + realSquare K D w = 0 by ring] at q
  apply q.congr'
  filter_upwards with j
  rw [square_div K d,add_div,sub_div,mul_div_assoc]
end

section
/-! I, 9.2. The Euler asymptotic for arbitrary approximating sequences. -/
variable {ι : Type*} [Fintype ι] (D : ι → LineBundleClass X) (w : ι → ℝ)
variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {B : ℕ → LineBundleClass X}
  [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
include ht d
variable {A : LineBundleClass X}

theorem arbitrary_defect (a : A.IsAmple) (ae : Additive.ofMul A ∈ X.effectiveClasses)
    (b : Tests K t B (realTest K D w))
    (s : Tendsto (fun j => cross K (B j) (B j) / t j ^ 2) atTop (𝓝 (realSquare K D w))) :
    Tendsto (fun j => eulerDefect K (B j) / t j ^ 2) atTop (𝓝 0) := by
  have z := negligible_at_zero K d a ae ht (tests_remainder K D w ht d.le b)
    (square_remainder K D w ht d.le b s)
  have r := z.add (defect_round K D w ht d.le)
  rw [zero_add] at r
  apply r.congr'
  filter_upwards with j
  rw [← add_div,← defect_mul K d.le,div_mul_cancel]

/-- The leading Euler term for any convergent sequence, with no
boundedness assumption on the unscaled differences. -/
theorem normalized_chi (a : A.IsAmple) (ae : Additive.ofMul A ∈ X.effectiveClasses)
    (b : Tests K t B (realTest K D w))
    (s : Tendsto (fun j => cross K (B j) (B j) / t j ^ 2) atTop (𝓝 (realSquare K D w))) :
    Tendsto (fun j => chi K (B j) / t j ^ 2) atTop (𝓝 (realSquare K D w / 2)) := by
  have v := arbitrary_defect K D w ht d a ae b s
  have r := (((constant_quadratic ht (2*chi K (1 : LineBundleClass X))).add s).add v).div_const 2
  rw [zero_add,add_zero] at r
  apply r.congr'
  filter_upwards with j
  rw [← add_div,← add_div,← twice_chi K d.le]
  ring
end

end
end EPI.Incidence.Coble.GeometricNef
