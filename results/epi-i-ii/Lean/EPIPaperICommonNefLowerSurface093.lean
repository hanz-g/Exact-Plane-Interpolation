import EPIPaperICommonNefUpperSurface093

/-! I, 9.2. A single lower coefficient for all approximants to a non-nef null ray. -/

/-! I, 9.2. Positive shift and extraction of a uniform lower coefficient. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {t : ℕ → ℝ} {x y : ℝ}

theorem small_subtraction (hx : x < 0) (hy : 0 < y) (b e : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < y - δ*e ∧ 0 < δ^2*b - 2*δ*x := by
  have h : Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have u := (h.mul_const b).sub (tendsto_const_nhds (x:=2*x))
  have v := (tendsto_const_nhds (x:=y)).sub (h.mul_const e)
  have p := u.eventually_const_lt (show (0:ℝ) < 0*b-2*x by linarith)
  have q := v.eventually_const_lt (show (0:ℝ) < y-0*e by linarith)
  obtain ⟨δ,a,c,f⟩ := (eventually_mem_nhdsWithin.and (q.and p)).exists
  refine ⟨δ,a,c,?_⟩
  convert mul_pos (Set.mem_Ioi.mp a) f using 1
  ring

/-- Turn an asymptotic lower estimate into a common positive coefficient. -/
theorem normalized_lower {f a z : ℕ → ℝ} (h : 0 < x)
    (p : Tendsto (fun j => f j / t j^2) atTop (𝓝 x))
    (q : Tendsto (fun j => a j / t j^2) atTop (𝓝 0))
    (u : ∀ᶠ j in atTop, f j ≤ z j + a j) :
    ∀ᶠ j in atTop, x/2 ≤ z j / t j^2 := by
  have w := p.sub q
  rw [sub_zero] at w
  filter_upwards [u,w.eventually_const_lt (half_lt_self h)] with j e i
  rw [← sub_div] at i
  exact i.le.trans (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr e) (sq_nonneg _))

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. An asymptotically positive Euler characteristic gives actual quadratic growth. -/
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
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (d : topologicalKrullDim X = 2)
  {A : LineBundleClass X} {P : LineBundleClass X → ℝ} {B : ℕ → LineBundleClass X}

/-- Subtraction by a rounded real multiple of an integral class. -/
def shifted (B : ℕ → LineBundleClass X) (t : ℕ → ℝ) (C : LineBundleClass X)
    (δ : ℝ) (j : ℕ) := B j * C ^ (-⌊δ*t j⌋)

include ht d

theorem tests_shifted (b : Tests K t B P) (C : LineBundleClass X) (δ : ℝ) :
    Tests K t (shifted B t C δ) (fun R => P R - δ * cross K C R) := by
  intro R
  apply ((b R).sub ((scaled_floor ht δ).mul_const (cross K C R))).congr'
  filter_upwards with j
  rw [shifted,cross_mul K d.le,cross_power K d.le,Int.cast_neg,add_div]
  ring

theorem positive_growth (a : A.IsAmple) (ae : Additive.ofMul A ∈ X.effectiveClasses)
    (b : Tests K t B P) (y : 0 < P A) {r : ℝ} (w : 0 < r)
    (v : Tendsto (fun j => chi K (B j) / t j^2) atTop (𝓝 r)) :
    ∀ᶠ j in atTop, r/2 ≤ sectionsDim K (B j) / t j^2 := by
  obtain ⟨L,c,_,h⟩ := chi_bounds K d a ae
  have q := (gauge_limit K ht b L).add (constant_quadratic ht c)
  rw [zero_add] at q
  refine normalized_lower (a:=fun j => gauge K L (B j) + c) w v ?_ ?_
  · simpa only [add_div] using q
  filter_upwards [(b A).eventually_const_lt y,ht.eventually (eventually_gt_atTop 0)] with j p f
  exact (h _).2 ((lt_div_iff₀ f).mp p |>.trans_eq' (zero_mul _)).le

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Subtracting the actual negative curve along the entire sequence. -/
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
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (d : topologicalKrullDim X = 2)
  {A : LineBundleClass X} {P : LineBundleClass X → ℝ} {B : ℕ → LineBundleClass X}
include ht d

theorem shifted_chi (b : Tests K t B P)
    (s : Tendsto (fun j => chi K (B j) / t j^2) atTop (𝓝 0))
    (C : LineBundleClass X) (δ : ℝ) :
    Tendsto (fun j => chi K (shifted B t C δ j) / t j^2)
      atTop (𝓝 ((δ^2*cross K C C - 2*δ*P C)/2)) := by
  have p := scaled_floor ht δ
  have q := product_quadratic p (b C)
  have u := (p.pow 2).mul_const (cross K C C)
  have v := (linear_quadratic ht p).mul_const (eulerDefect K C)
  have z := ((((s.const_mul 2).sub (q.const_mul 2)).add u).sub v).div_const 2
  rw [show (2*0 - 2*(δ*P C) + δ^2*cross K C C - 0*eulerDefect K C)/2 =
    (δ^2*cross K C C - 2*δ*P C)/2 by ring] at z
  apply z.congr'
  filter_upwards with j
  rw [shifted,← mul_div_cancel_left₀ (chi K (B j * C ^ (-⌊δ*t j⌋))) (show (2:ℝ) ≠ 0 by norm_num),
    chi_twist K d.le,Int.cast_neg]
  ring

omit [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem shift_sections {I : X.IdealSheafData} (c : I.IsEffectiveCartier)
    (B : ℕ → LineBundleClass X) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ j in atTop, sectionsDim K (shifted B t (divisor c) δ j) ≤ sectionsDim K (B j) := by
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j h
  let m := ⌊δ*t j⌋.toNat
  have e : (m:ℤ) = ⌊δ*t j⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_pos p h).le)
  rw [shifted,← e,zpow_neg,zpow_natCast,divisor,inv_pow,inv_inv]
  unfold sectionsDim
  apply Nat.cast_le.mpr
  clear e
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact (subtract K d.le c _).1.trans ih

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. A single strictly positive coefficient works for every approximating sequence. -/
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
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2) {A : LineBundleClass X}

/-- Numerical approximation expressed entirely in integral intersection
tests and the self-intersection polynomial. -/
def Approaches (t : ℕ → ℝ) (B : ℕ → LineBundleClass X) : Prop :=
  Tendsto t atTop atTop ∧ Tests K t B (realTest K D w) ∧
    Tendsto (fun j => cross K (B j) (B j) / t j^2) atTop (𝓝 (realSquare K D w))

def Subquadratic (t : ℕ → ℝ) (B : ℕ → LineBundleClass X) : Prop :=
  Tendsto (fun j => sectionsDim K (B j) / t j^2) atTop (𝓝 0)

include d

theorem nonnef_growth (a : A.IsAmple) (ae : Additive.ofMul A ∈ X.effectiveClasses)
    (pa : 0 < realTest K D w A) (s : realSquare K D w = 0)
    (h : ¬ CurveNef (realTest K D w)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t B, Approaches K D w t B →
      ∀ᶠ j in atTop, r ≤ sectionsDim K (B j) / t j^2 := by
  unfold CurveNef at h
  push Not at h
  obtain ⟨I,_,c,p⟩ := h
  let C := divisor c
  obtain ⟨δ,e,f,g⟩ := small_subtraction p pa (cross K C C) (cross K C A)
  refine ⟨_,half_pos (half_pos g),?_⟩
  rintro t B ⟨ht,b,q⟩
  have u := normalized_chi K D w ht d a ae b q
  rw [s,zero_div] at u
  have v := shifted_chi K ht d b u C δ
  have y := positive_growth K ht d a ae (tests_shifted K ht d b C δ) f (half_pos g) v
  filter_upwards [y,shift_sections K ht d c B e] with j m z
  exact m.trans (div_le_div_of_nonneg_right z (sq_nonneg _))

theorem round_approaches {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Approaches K D w t (fun j => integralRound D w (t j)) :=
  ⟨ht,tests_round K D w ht d.le,mixed_round K D w ht d.le (tests_round K D w ht d.le)⟩

end
end EPI.Incidence.Coble.GeometricNef
