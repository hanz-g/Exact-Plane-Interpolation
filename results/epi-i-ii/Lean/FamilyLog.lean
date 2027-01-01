import EPIPaperICommonTraceLogCanonical094

/-! # The logarithmic test for a specified family

Separate the intrinsic obstruction from the directions missed by a
particular Kodaira–Spencer map. The second condition is coverage modulo
the image of H¹ of the logarithmic tangent sheaf. There is no assumption
of a full slice or a surjective KS map, even in the final equivalence.
-/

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
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open MonoidalClosed EPI.Incidence.NormalDirections.Tangent
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open EPI.Incidence.NormalDirections.Nested
open TauCeti.AlgebraicGeometry.BlowupTower
open EPI.Incidence.NormalDirections

section
variable {J : Type*} [Fintype J] (C : J → X.IdealSheafData)
  [HasBiproduct (branches C)]
  {U : Type*} (κ : U → Cohomology (tangent K X) 1)

/-- Coverage modulo directions preserving each component. This makes sense
even before one has put linear coordinates on the set of base directions. -/
def CoversModuloLog : Prop :=
  ∀ z : Cohomology (tangent K X) 1, ∃ v : U, ∃ w : Cohomology (logTangent K C) 1,
    z = κ v + cohomologyMap (kernel.ι (normalSum K C)) 1 w

omit [Fintype J] in
/-- A surjective KS map makes the family condition automatic. -/
theorem covers_of_surjective (surj : Function.Surjective κ) :
    CoversModuloLog (K:=K) C κ := by
  intro z
  obtain ⟨v,rfl⟩ := surj z
  exact ⟨v,0,by rw [map_zero,add_zero]⟩

variable (h : (logSequence K C).ShortExact)
include h

/-- The two obstructions, one intrinsic and one depending on the chosen family. -/
theorem normal_coverage :
    Function.Surjective (normalArrow K C ∘ κ) ↔
      Function.Surjective (normalArrow K C) ∧ CoversModuloLog (K:=K) C κ := by
  let a := cohomologyMap (kernel.ι (normalSum K C)) 1
  let f := normalRestriction K C
  have e : Function.Exact a f := exact_cohomologyMap_cohomologyMap h 1
  have eq (x y : Cohomology (tangent K X) 1) :
      normalArrow K C x = normalArrow K C y ↔ f x = f y := by
    rw [normalArrow_apply, normalArrow_apply]
    exact (normalCohomology K C 1).injective.eq_iff
  constructor
  · intro surj
    refine ⟨Function.Surjective.of_comp surj, fun z => ?_⟩
    obtain ⟨v,hv⟩ := surj (normalArrow K C z)
    have hz : f (z - κ v) = 0 := by
      rw [map_sub, (eq (κ v) z).mp hv, sub_self]
    obtain ⟨w,hw⟩ := (e _).mp hz
    exact ⟨v,w,sub_eq_iff_eq_add'.mp hw.symm⟩
  · rintro ⟨surj,sp⟩ y
    obtain ⟨z,rfl⟩ := surj y
    obtain ⟨v,w,rfl⟩ := sp z
    refine ⟨v,(eq _ _).mpr ?_⟩
    change f (κ v) = f (κ v + a w)
    rw [map_add, (e (a w)).mpr ⟨w,rfl⟩, add_zero]

/-- Exact form valid without assuming that the ambient H² vanishes. -/
theorem intrinsic_log_injective :
    Function.Surjective (normalArrow K C) ↔
      Function.Injective (cohomologyMap (kernel.ι (normalSum K C)) 2) := by
  let g := cohomologyMap (kernel.ι (normalSum K C)) 2
  let δ := logConnecting K C h
  have e : Function.Exact δ g := exact_cohomologyδ_cohomologyMap h 1 2 rfl
  constructor
  · intro surj
    have zero (t : Cohomology (logTangent K C) 2) (ht : g t = 0) : t = 0 := by
      obtain ⟨z,rfl⟩ := (e t).mp ht
      obtain ⟨a,ha⟩ := surj (normalCohomology K C 1 z)
      rw [normalArrow_apply] at ha
      exact (exact_ambient K C h z).mpr ⟨a,(normalCohomology K C 1).injective ha⟩
    intro x y he
    change g x = g y at he
    exact sub_eq_zero.mp (zero (x-y) (by rw [map_sub, he, sub_self]))
  · intro inj z
    apply (exact_log K C h z).mp
    apply inj
    exact ((e _).mpr ⟨(normalCohomology K C 1).symm z, rfl⟩).trans (map_zero g).symm
end

section
variable [IsAlgClosed K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T) [T.toBase.IsOver (Spec (.of K))]
  [X.IsProjectiveOver K] [Smooth (X ↘ Spec (.of K))]
  {S Y : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) (p : Y ⟶ S) [Smooth p] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of K)) p s)
  {J : Type*} [Fintype J] (C : J → X.IdealSheafData)
  [∀ a, IsIntegral (C a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((C a).subscheme ↘ Spec (.of K))]
  (d : ∀ a, (C a).IsEffectiveCartier)
  (negative : ∀ a, classIntersectionNumber K X
    (EPI.Incidence.Coble.SectionCurve.divisor (d a))
    (EPI.Incidence.Coble.SectionCurve.divisor (d a)) < 0)

omit [IsAlgClosed K] in
include negative in
/-- For an arbitrary smooth family the ambient obstruction is the
kernel of the map forgetting the divisor on H². -/
theorem family_log_injective (snc : ∀ x, CrossingsAt K C x) :
    Realizes K s p b C ↔
      Function.Injective (cohomologyMap (kernel.ι (normalSum K C)) 2) ∧
      CoversModuloLog (K:=K) C (kodairaSpencer K s p b) := by
  have e := (log_cartier K C d snc).1
  rw [negative_2_2 K s p b C d negative, normal_coverage (K:=K) C _ e,
    intrinsic_log_injective (K:=K) C e]

include hV hT negative in
/-- For a plane tower the second test in the conjunction is exactly
what has to be added to the logarithmic test for a non-full family. -/
theorem family_logarithmic_test (snc : ∀ x, CrossingsAt K C x)
    (h₂ : Subsingleton (Cohomology (tangent K X) 2)) :
    Realizes K s p b C ↔
      Subsingleton (Cohomology (functional (logTangent K C) ⊗
        differentialForms K (X ↘ Spec (.of K)) 2) 0) ∧
      CoversModuloLog (K:=K) C (kodairaSpencer K s p b) := by
  have := (marked_plane K hV T hT).2.2.1
  have := coherent_log (K:=K) C d
  have e := (log_cartier K C d snc).1
  rw [negative_2_2 K s p b C d negative, normal_coverage (K:=K) C _ e,
    normalArrow_surjective_iff K C e h₂, canonical_forms hV T hT (logTangent K C)]
end

end
end EPI.Incidence.SurfaceTrace
