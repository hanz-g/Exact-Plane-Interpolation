import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import EPIPaperICommonNefUniformCost
import EPIPaperICommonNefTwistCost093

/-! I, 9.2. The Euler defect and effective lower bounds by the first nonempty twist. -/

/-! I, 9.2. Eliminate the unknown twisting index by completing a square. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {x y m n q a b c t z : ℝ}

/-- Completing the square removes the unknown index of the first
nonempty twist. The variable penalty z may be set to zero when the
linear term has nonnegative sign. -/
theorem twist_discriminant (hq : 1 ≤ q)
    (hs : -(n*y) ≤ |n| * z)
    (h : 2*x + 2*n*y + n^2*q + n*m ≤ 2*(a + |n| * b + c + t)) :
    x ≤ a + c + t + (b+|m|)^2 + z^2 := by
  have w := neg_le_abs (n*m)
  rw [abs_mul] at w
  have e := sq_nonneg (|n|-(b+|m|+z))
  rw [sub_sq,sq_abs] at e
  nlinarith only [h,hs,w,e,sq_nonneg (b+|m|-z),
    mul_nonneg (abs_nonneg n) (abs_nonneg m),
    mul_le_mul_of_nonneg_left hq (sq_nonneg n)]

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Euler characteristic of every integral translate. -/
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
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X ≤ 2)

/-- The real-valued intersection form on integral classes. -/
abbrev cross (B C : LineBundleClass X) : ℝ := classIntersectionNumber K X B C

abbrev chi (B : LineBundleClass X) : ℝ := euler K B

abbrev sectionsDim (B : LineBundleClass X) : ℝ := betti K B 0

/-- Expressed by differences of Euler characteristics so the
definition is independent of the chosen dimension witness. -/
def eulerDefect (B : LineBundleClass X) : ℝ := chi K B - chi K B⁻¹

include d

theorem twice_chi (B : LineBundleClass X) :
    2 * chi K B = 2 * chi K (1 : LineBundleClass X) + cross K B B + eulerDefect K B := by
  have p := two_mul_eulerCharBelow K d B
  rw [eulerCharLinearForm_apply] at p
  unfold eulerDefect chi euler cross
  exact_mod_cast p

theorem chi_twist (B A : LineBundleClass X) (n : ℤ) :
    2 * chi K (B*A^n) = 2*chi K B + 2*n*cross K B A +
      (n:ℝ)^2*cross K A A + n*eulerDefect K A := by
  have p := two_mul_eulerCharBelow_zpow_mul_zpow K d B A 1 n
  rw [eulerCharLinearForm_apply,eulerCharLinearForm_apply,zpow_one] at p
  have r := twice_chi K d B
  have t := congrArg (fun z : ℤ => (z : ℝ)) p
  simp only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_sub,Int.cast_one,
    Int.cast_ofNat, toMul_ofMul] at t
  unfold eulerDefect chi euler cross at r ⊢
  linarith only [r,t]

omit [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem effective_chi {B : LineBundleClass X} (p : 0 < betti K B 0) :
    chi K B ≤ sectionsDim K B + betti K (1 : LineBundleClass X) 2 := by
  have h := top_bound K d p 1
  rw [one_mul] at h
  unfold chi sectionsDim
  rw [surface_euler]
  exact_mod_cast (show (betti K B 0 : ℤ)-betti K B 1+betti K B 2 ≤
    betti K B 0 + betti K (1 : LineBundleClass X) 2 by omega)

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Transfer from an arbitrary first nonempty twist to the original class. -/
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
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X = 2)
variable {A : LineBundleClass X}
variable (L : List (LineBundleClass X)) (c : ℝ)

def twistConstant (A : LineBundleClass X) : ℝ :=
  c + betti K (1 : LineBundleClass X) 2 + (gauge K L A + |eulerDefect K A|)^2

include d

theorem first_twist_bound (a : A.IsAmple)
    (costH : ∀ B, sectionsDim K B ≤ sectionsDim K (B/A) + (gauge K L B + c))
    (B : LineBundleClass X) (n : ℤ) (z : ℝ)
    (u : 0 < betti K (B*A^n) 0) (e : betti K (B*A^n/A) 0 = 0)
    (s : -((n:ℝ)*cross K B A) ≤ |(n:ℝ)| * z) :
    chi K B ≤ gauge K L B + twistConstant K L c A + z^2 := by
  have p := classIntersectionNumber_pos_of_isAmple K d a a
  have q : 1 ≤ cross K A A := by
    unfold cross
    exact_mod_cast (show (1:ℤ) ≤ classIntersectionNumber K X A A by omega)
  have h := costH (B*A^n)
  rw [show sectionsDim K (B*A^n/A) = 0 by simp [sectionsDim,e],zero_add] at h
  have t := effective_chi K d.le u
  have g := gauge_mul_power K L d.le B A n
  have r := chi_twist K d.le B A n
  unfold twistConstant
  rw [← add_assoc,← add_assoc]
  apply twist_discriminant q s
  linarith only [r,t,h,g]

theorem positive_twist_bound (a : A.IsAmple)
    (costH : ∀ B, sectionsDim K B ≤ sectionsDim K (B/A) + (gauge K L B + c))
    (B : LineBundleClass X) (b : 0 ≤ cross K B A) (e : betti K B 0 = 0) :
    chi K B ≤ gauge K L B + twistConstant K L c A := by
  obtain ⟨n,u,v⟩ := first_twist K a B e
  have w := first_twist_bound K d L c a costH B n 0
  rw [zpow_natCast,Int.cast_natCast,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at w
  exact w u v (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) b))

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Uniform numerical control of the Euler characteristic on both sides. -/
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
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X = 2)
variable {A : LineBundleClass X}

/-- Two bounds for all integral divisor classes at once. The second
one replaces a surface-duality argument in the positive half-space.
The first also controls the linear part of the Euler characteristic
on sequences whose normalized classes tend to zero. -/
theorem chi_bounds (d : topologicalKrullDim X = 2) (a : A.IsAmple)
    (ae : Additive.ofMul A ∈ X.effectiveClasses) :
    ∃ (L : List (LineBundleClass X)) (C : ℝ), 0 ≤ C ∧ ∀ B : LineBundleClass X,
      chi K B ≤ gauge K L B + C + cross K B A ^ 2 ∧
      (0 ≤ cross K B A → chi K B ≤ sectionsDim K B + (gauge K L B + C)) := by
  obtain ⟨L,c,hc,h⟩ := effective_cost K d.le ae
  let C := twistConstant K L c A
  have m : (betti K (1 : LineBundleClass X) 2 : ℝ) ≤ C := by
    unfold C twistConstant
    exact (le_add_of_nonneg_left hc).trans (le_add_of_nonneg_right (sq_nonneg _))
  have p := (Nat.cast_nonneg _).trans m
  refine ⟨L,C,p,?_⟩
  intro B
  constructor
  · obtain ⟨n,u,v⟩ := first_at_integer K d a B
    rw [← sq_abs (cross K B A)]
    refine first_twist_bound K d L c a h B n _ u v ?_
    rw [← abs_mul]
    exact neg_le_abs _
  intro b
  rcases Nat.eq_zero_or_pos (betti K B 0) with e|t
  · rw [show sectionsDim K B = 0 by simp [sectionsDim,e],zero_add]
    exact positive_twist_bound K d L c a h B b e
  · exact (effective_chi K d.le t).trans (add_le_add le_rfl
      (m.trans (le_add_of_nonneg_left (gauge_pos K L B))))

theorem ample_power (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProjectiveOver K] [IsIntegral X] {A : LineBundleClass X} (a : A.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ (A^n).IsAmple ∧ Additive.ofMul (A^n) ∈ X.effectiveClasses := by
  obtain ⟨L,rfl⟩ := mk_surjective A
  obtain ⟨n,h⟩ := L.exists_isGloballyGenerated_tensorPow a
  refine ⟨n+1,Nat.succ_pos _,a.pow (Nat.succ_pos _),?_⟩
  rw [← LineBundleClass.mk_tensorPow]
  exact effective_of_sections K (sections_of_generated K _ (h _ n.le_succ))

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Linearity of the defect, without choosing a canonical divisor. -/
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
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X ≤ 2)

include d

theorem defect_mul (B C : LineBundleClass X) :
    eulerDefect K (B*C) = eulerDefect K B + eulerDefect K C := by
  unfold eulerDefect chi euler
  rw [mul_inv,eulerCharBelow_mul K d,eulerCharBelow_mul K d,
    classIntersectionNumber_inv_inv K d]
  push_cast
  ring

theorem defect_power (B : LineBundleClass X) (n : ℤ) :
    eulerDefect K (B^n) = n*eulerDefect K B := by
  have r := map_zsmul (eulerCharLinearForm K d) n (Additive.ofMul B)
  rw [← ofMul_zpow,eulerCharLinearForm_apply,eulerCharLinearForm_apply,
    toMul_ofMul,toMul_ofMul,smul_eq_mul] at r
  unfold eulerDefect chi euler
  exact_mod_cast r

omit d [X.IsProjectiveOver K] [IsIntegral X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem defect_inv (B : LineBundleClass X) :
    eulerDefect K B⁻¹ = -eulerDefect K B := by rw [eulerDefect,eulerDefect,inv_inv,neg_sub]

theorem gauge_inv (L : List (LineBundleClass X)) (B : LineBundleClass X) :
    gauge K L B⁻¹ = gauge K L B := by
  induction L with
  | nil => simp [gauge_nil]
  | cons C T ih =>
    rw [gauge_cons,gauge_cons,classIntersectionNumber_inv_right K d,Int.cast_neg,abs_neg,ih]

end
end EPI.Incidence.Coble.GeometricNef

/-! I, 9.2. Quadratic control of the defect without a finite generation theorem. -/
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
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X = 2)
variable {A : LineBundleClass X}
include d

/-- A bound on the Euler defect using only finitely many numerical
intersections. In particular no finite generation theorem for the
numerical lattice is needed to estimate this error term. -/
theorem defect_bound (a : A.IsAmple) (ae : Additive.ofMul A ∈ X.effectiveClasses) :
    ∃ (L : List (LineBundleClass X)) (C : ℝ), ∀ B : LineBundleClass X,
      |eulerDefect K B| ≤ 2 * gauge K L B + C + 2 * cross K B A ^ 2 - cross K B B := by
  obtain ⟨L,C,_,h⟩ := chi_bounds K d a ae
  refine ⟨L,2*C-2*chi K (1 : LineBundleClass X),?_⟩
  intro B
  have t := (h B⁻¹).1
  have r := twice_chi K d.le B⁻¹
  rw [gauge_inv K d.le L,show cross K B⁻¹ A = -cross K B A by
    simp only [cross,classIntersectionNumber_inv_left K d.le,Int.cast_neg],neg_sq] at t
  rw [defect_inv,show cross K B⁻¹ B⁻¹ = cross K B B by
    rw [cross,classIntersectionNumber_inv_inv K d.le]] at r
  exact abs_le.mpr ⟨by linarith only [t,r],by linarith only [(h B).1,twice_chi K d.le B]⟩

end
end EPI.Incidence.Coble.GeometricNef
