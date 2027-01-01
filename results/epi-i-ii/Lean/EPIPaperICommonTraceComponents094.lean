import EPIPaperICommonTracePositiveCone094
import EPIPaperICommonNefTwistCost093

/-! I 2.6. Adding the components of an effective divisor in connected order. -/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]

section
/-! Paper I, Proposition 2.6. Extracting a component which meets the partial sum. -/
open EPI.Incidence.Coble.SectionCurve
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)

/-- Additive notation for divisor classes, keeping the underlying
intersection pairing and the given base field. -/
abbrev meet (k : Type u) [Field k] {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    (A B : Additive (LineBundleClass Z)) : ℤ :=
  classIntersectionNumber k Z A.toMul B.toMul

include dim in
theorem meet_add (a b t : Additive (LineBundleClass X)) :
    meet K (a+b) t = meet K a t + meet K b t :=
  classIntersectionNumber_mul_left K dim.le a.toMul b.toMul t.toMul

include dim in
theorem meet_zero (t : Additive (LineBundleClass X)) : meet K 0 t = 0 := by
  have h := meet_add (K:=K) dim 0 0 t
  rw [zero_add] at h
  omega

omit [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem meet_comm (a b : Additive (LineBundleClass X)) : meet K a b = meet K b a := by
  unfold meet
  rw [classIntersectionNumber_comm]

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData

include dim in
theorem component {a b : Additive (LineBundleClass X)} (hb : b ∈ X.effectiveClasses)
    (p : 0 < meet K a b) :
    ∃ (I : X.IdealSheafData) (_ : IsIntegral I.subscheme) (c : I.IsEffectiveCartier),
      Additive.ofMul (divisor c) ∈ X.effectiveClasses ∧
      Additive.ofMul (divisor c) ≠ 0 ∧
      b - Additive.ofMul (divisor c) ∈ X.effectiveClasses ∧
      0 < meet K a (Additive.ofMul (divisor c)) := by
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have h : classIntersectionNumber K X a.toMul⁻¹ b.toMul < 0 := by
    rw [classIntersectionNumber_inv_left K dim.le]
    exact neg_neg_of_pos p
  obtain ⟨z,d,r⟩ := exists_sub_ofMul_primeDivisorClass_mem_effectiveClasses_of_neg K dim hb h
  rw [classIntersectionNumber_inv_left K dim.le] at r
  have u := neg_neg_iff_pos.mp r
  refine ⟨_,inferInstance,isEffectiveCartier_vanishingIdeal_closure_singleton z.property,
    Scheme.ofMul_primeDivisorClass_mem_effectiveClasses z,?_,d,u⟩
  intro q
  change Additive.ofMul (LineBundleClass.primeDivisorClass z) = 0 at q
  change 0 < meet K a (Additive.ofMul (LineBundleClass.primeDivisorClass z)) at u
  rw [q,meet_comm,meet_zero (K:=K) dim] at u
  exact lt_irrefl _ u
end

section
/-! Paper I, Proposition 2.6. Induction on a connected effective class. -/
open EPI.Incidence.Coble.SectionCurve
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
include dim

/-- Induction in a numerically one-connected effective class. One
prime component can be added at a time, meeting the preceding divisor
strictly positively after the first step. Multiplicities are allowed. -/
theorem connected_induction {D : Additive (LineBundleClass X)}
    (hD : D ∈ X.effectiveClasses)
    (conn : ∀ a b : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
      b ∈ X.effectiveClasses → a ≠ 0 → b ≠ 0 → a+b = D → 0 < meet K a b)
    {H : LineBundleClass X} (ample : H.IsAmple)
    (P : Additive (LineBundleClass X) → Prop) (start : P 0)
    (step : ∀ a, P a → ∀ (I : X.IdealSheafData) (_ : IsIntegral I.subscheme)
      (c : I.IsEffectiveCartier), a = 0 ∨ 0 < meet K a (Additive.ofMul (divisor c)) →
        P (a + Additive.ofMul (divisor c))) : P D := by
  let t := Additive.ofMul H
  have pos : ∀ b : Additive (LineBundleClass X), b ∈ X.effectiveClasses →
      b ≠ 0 → 0 < meet K b t :=
    fun _ hb u => classIntersectionNumber_pos_of_mem_effectiveClasses K dim hb u ample
  suffices ∀ n : ℕ, ∀ a b : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
      b ∈ X.effectiveClasses → a+b = D → P a → (meet K b t).toNat < n → P D by
    exact this ((meet K D t).toNat+1) 0 D X.effectiveClasses.zero_mem hD
      (zero_add _) start (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a b _ _ _ _ h; omega
  | succ n ih =>
    intro a b ha hb e pa h
    by_cases u : b = 0
    · subst b
      rw [add_zero] at e
      exact e ▸ pa
    have q : 0 < meet K (if a = 0 then t else a) b := by
      split
      · rw [meet_comm]
        exact pos _ hb u
      · exact conn a b ha hb ‹a ≠ 0› u e
    obtain ⟨I,i,c,hc,pc,sub,r⟩ := component (K:=K) dim hb q
    let C := Additive.ofMul (divisor c)
    have p : a = 0 ∨ 0 < meet K a C := by
      split at r
      · exact Or.inl ‹_›
      · exact Or.inr r
    refine ih (a+C) (b-C) (X.effectiveClasses.add_mem ha hc) sub ?_ (step _ pa I i c p) ?_
    · rw [← e]; abel
    · have hh := meet_add (K:=K) dim (b-C) C t
      rw [sub_add_cancel] at hh
      have pc' : 0 < meet K C t := pos _ hc pc
      have pb := pos _ hb u
      omega
end

section
/-! Paper I, Proposition 2.6. Induction for ample effective classes in signed coordinates. -/
open EPI.Incidence.Coble.SectionCurve
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
variable {ι : Type*} [Fintype ι] (D : PlaneData K ι X)
include dim D

/-- No smoothness or reducedness of the effective divisor is needed.
In particular we do not need a smooth hyperplane section. -/
theorem ample_induction {H : LineBundleClass X} (ample : H.IsAmple)
    (eff : Additive.ofMul H ∈ X.effectiveClasses)
    (P : Additive (LineBundleClass X) → Prop) (start : P 0)
    (step : ∀ a, P a → ∀ (I : X.IdealSheafData) (_ : IsIntegral I.subscheme)
      (c : I.IsEffectiveCartier), a = 0 ∨ 0 < meet K a (Additive.ofMul (divisor c)) →
        P (a + Additive.ofMul (divisor c))) : P (Additive.ofMul H) := by
  apply connected_induction dim eff _ ample P start step
  intro a b ha hb na nb e
  have m : a.toMul * b.toMul = H := congrArg Additive.toMul e
  apply positive_split D dim.le (A:=a.toMul) (B:=b.toMul) na nb
  · rw [m]
    exact (classIntersectionNumber_pos_of_mem_effectiveClasses K dim ha na ample).le
  · rw [m]
    exact (classIntersectionNumber_pos_of_mem_effectiveClasses K dim hb nb ample).le
  · rw [m]
    exact classIntersectionNumber_pos_of_isAmple K dim ample ample
end

end
end EPI.Incidence.SurfaceTrace
