import EPIPaperICommonNefCurveCost093
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Effective
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample

/-! I, 9.2. Uniform control for arbitrary effective divisors and the first twist. -/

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

section
/-! I, 9.2. Induction over all effective classes on a locally factorial scheme. -/
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData

variable [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

omit [X.Over (Spec (.of K))] in
/-- Induct along prime components with their multiplicities.
No representative smooth or reduced hyperplane section is required. -/
theorem induction_effective (P : LineBundleClass X → Prop)
    (h₀ : P 1)
    (h₁ : ∀ (I : X.IdealSheafData) (_ : IsIntegral I.subscheme)
      (e : I.IsEffectiveCartier), P (divisor e))
    (h₂ : ∀ A B, P A → P B → P (A*B)) {A : LineBundleClass X}
    (h : Additive.ofMul A ∈ X.effectiveClasses) : P A := by
  classical
  let S : AddSubmonoid (Additive (LineBundleClass X)) :=
    { carrier := {a | P a.toMul}
      zero_mem' := h₀
      add_mem' := fun {a b} => h₂ a.toMul b.toMul }
  obtain ⟨D,p,e⟩ := Scheme.mem_effectiveClasses_iff_exists_weilDivisor.mp h
  change Additive.ofMul A ∈ S
  rw [← e]
  rw [← Finsupp.sum_single D]
  rw [Finsupp.sum,map_sum]
  refine S.sum_mem fun η _ => ?_
  rw [weilToLineBundleClassHom_single,← Int.toNat_of_nonneg (p η),Nat.cast_smul_eq_nsmul]
  apply S.nsmul_mem
  exact h₁ _ (by infer_instance) (isEffectiveCartier_vanishingIdeal_closure_singleton η.property)
end

section
/-! I, 9.2. A finite list of numerical tests controls all twists. -/
variable (L : List (LineBundleClass X))

/-- A finite numerical seminorm. Repetitions count multiplicities. -/
def gauge (B : LineBundleClass X) : ℝ :=
  (L.map fun C => |(classIntersectionNumber K X C B : ℝ)|).sum

theorem gauge_nil (B : LineBundleClass X) : gauge K [] B = 0 := by
  simp [gauge]

theorem gauge_cons (A B : LineBundleClass X) :
    gauge K (A :: L) B = |(classIntersectionNumber K X A B : ℝ)| + gauge K L B := by
  simp [gauge]

theorem gauge_pos (B : LineBundleClass X) : 0 ≤ gauge K L B := by
  induction L with
  | nil => rw [gauge_nil]
  | cons A _ ih => rw [gauge_cons]; exact add_nonneg (abs_nonneg _) ih

theorem gauge_append (M : List (LineBundleClass X)) (B : LineBundleClass X) :
    gauge K (L ++ M) B = gauge K L B + gauge K M B := by
  simp [gauge]

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X ≤ 2)
include d

theorem gauge_div (B A : LineBundleClass X) :
    gauge K L (B / A) ≤ gauge K L B + gauge K L A := by
  induction L with
  | nil => simp [gauge_nil]
  | cons C T ih =>
    rw [gauge_cons,gauge_cons,gauge_cons,div_eq_mul_inv,
      classIntersectionNumber_mul_right K d,classIntersectionNumber_inv_right K d,
      Int.cast_add,Int.cast_neg,← sub_eq_add_neg]
    rw [div_eq_mul_inv] at ih
    exact (add_le_add (abs_sub _ _) ih).trans_eq (add_add_add_comm _ _ _ _)

theorem gauge_mul_power (B A : LineBundleClass X) (n : ℤ) :
    gauge K L (B*A^n) ≤ gauge K L B + |(n:ℝ)| * gauge K L A := by
  induction L with
  | nil => simp [gauge_nil]
  | cons C T ih =>
    rw [gauge_cons,gauge_cons,gauge_cons,classIntersectionNumber_mul_right K d,
      classIntersectionNumber_zpow_right K d,Int.cast_add,Int.cast_mul,mul_add]
    have u := abs_add_le (classIntersectionNumber K X C B : ℝ)
      ((n:ℝ) * classIntersectionNumber K X C A)
    rw [abs_mul] at u
    exact (add_le_add u ih).trans_eq (add_add_add_comm _ _ _ _)
end

section
/-! I, 9.2. Uniform section cost for any effective divisor. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X ≤ 2)

def HasCost (A : LineBundleClass X) : Prop :=
  ∃ (L : List (LineBundleClass X)) (c : ℝ), 0 ≤ c ∧ ∀ B,
    (betti K B 0 : ℝ) ≤ betti K (B/A) 0 + (gauge K L B + c)

include d

theorem cost_mul {A B : LineBundleClass X} (h : HasCost K A) (q : HasCost K B) :
    HasCost K (A*B) := by
  obtain ⟨L,c,hc,u⟩ := h
  obtain ⟨M,b,hb,v⟩ := q
  refine ⟨L ++ M,c+b+gauge K M A,add_nonneg (add_nonneg hc hb) (gauge_pos K M A),?_⟩
  intro T
  have a := v (T/A)
  rw [← div_mul_eq_div_div] at a
  rw [gauge_append]
  linarith only [a,u T,gauge_div K M d T A]

/-- One uniform cost for the complete divisor, independent of the
variable class. This includes arbitrary intersections between components. -/
theorem effective_cost {A : LineBundleClass X} (h : Additive.ofMul A ∈ X.effectiveClasses) :
    HasCost K A := by
  have : AlgebraicGeometry.IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  refine induction_effective (HasCost K) ?_ ?_ (fun _ _ => cost_mul K d) h
  · exact ⟨[],0,le_rfl,by simp [gauge_nil]⟩
  · intro I hi c
    refine ⟨[divisor c],curveConstants K I,Nat.cast_nonneg _,?_⟩
    intro B
    rw [gauge_cons,gauge_nil,add_zero]
    exact_mod_cast restore_prime K d c B
end

section
/-! I, 9.2. Twisting by an ample line eventually reaches the effective cone. -/
variable [X.IsProjectiveOver K] [IsIntegral X] {A : LineBundleClass X}

theorem sections_of_generated (L : InvertibleSheaf X) (h : L.IsGloballyGenerated) :
    0 < betti K (mk L) 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨s,hs⟩ := h x
  have sn : s ≠ 0 := by rintro rfl; simp at hs
  have := finite_cohomology_of_isProper K L.obj 0
  rw [betti_mk]
  apply Nat.pos_of_ne_zero
  intro h₀
  have : Subsingleton (Cohomology L.obj 0) := (Module.finrank_eq_zero_iff_of_free K _).mp h₀
  exact sn ((cohomologyZeroBaseLinearEquiv K X L.obj).symm.injective.subsingleton.elim _ _)

theorem ample_reaches (a : A.IsAmple) (B : LineBundleClass X) :
    ∃ m : ℕ, 0 < betti K (B*A^m) 0 := by
  obtain ⟨L,rfl⟩ := mk_surjective A
  obtain ⟨M,rfl⟩ := mk_surjective B
  obtain ⟨m,h⟩ := L.exists_isGloballyGenerated_tensorProduct_tensorPow a M
  refine ⟨m,?_⟩
  rw [← LineBundleClass.mk_tensorPow,← LineBundleClass.mk_tensorProduct]
  exact sections_of_generated K _ (h m le_rfl)

omit [X.IsProjectiveOver K] in
theorem effective_of_sections (h : 0 < betti K A 0) :
    Additive.ofMul A ∈ X.effectiveClasses := by
  obtain ⟨I,c,e⟩ := represented K h
  simpa only [e,inv_inv] using Scheme.ofMul_inv_mk_toInvertibleSheaf_mem_effectiveClasses c
end

section
/-! I, 9.2. A first nonempty twist with empty predecessor on every ample line. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (d : topologicalKrullDim X = 2)
variable {A : LineBundleClass X}

omit [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem first_twist (a : A.IsAmple) (B : LineBundleClass X) (z : betti K B 0 = 0) :
    ∃ n : ℕ, 0 < betti K (B*A^n) 0 ∧ betti K (B*A^n/A) 0 = 0 := by
  classical
  have t := ample_reaches K a B
  refine ⟨Nat.find t,Nat.find_spec t,?_⟩
  have p : 0 < Nat.find t := by
    by_contra! h
    have s := Nat.find_spec t
    simp [Nat.eq_zero_of_le_zero h,z] at s
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have e := Nat.find_min t (show m < Nat.find t by rw [hm]; exact Nat.lt_succ_self _)
  rw [hm,pow_succ,← mul_assoc,mul_div_cancel_right]
  exact Nat.eq_zero_of_not_pos e

include d

theorem ample_empty (a : A.IsAmple) {B : LineBundleClass X}
    (q : classIntersectionNumber K X B A < 0) : betti K B 0 = 0 := by
  by_contra e
  exact q.not_ge (classIntersectionNumber_nonneg_of_mem_effectiveClasses K d
    (effective_of_sections K (Nat.pos_of_ne_zero e)) a)

theorem first_at_integer (a : A.IsAmple) (B : LineBundleClass X) :
    ∃ n : ℤ, 0 < betti K (B*A^n) 0 ∧ betti K (B*A^n/A) 0 = 0 := by
  let n := -((classIntersectionNumber K X B A).natAbs : ℤ) - 1
  have s := classIntersectionNumber_pos_of_isAmple K d a a
  have z : classIntersectionNumber K X (B*A^n) A < 0 := by
    rw [classIntersectionNumber_mul_left K d.le,classIntersectionNumber_zpow_left K d.le]
    have hn : n < 0 := by dsimp [n]; omega
    have u := mul_le_mul_of_nonpos_left (show (1:ℤ) ≤ classIntersectionNumber K X A A by omega) hn.le
    dsimp [n] at hn u ⊢
    rw [mul_one] at u
    omega
  obtain ⟨m,t,p⟩ := first_twist K a _ (ample_empty K d a z)
  refine ⟨n + (m:ℤ),?_⟩
  rw [zpow_add,zpow_natCast,← mul_assoc]
  exact ⟨t,p⟩
end

end
end EPI.Incidence.Coble.GeometricNef
