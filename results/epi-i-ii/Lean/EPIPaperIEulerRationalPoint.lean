import EPIPaperIEulerEmbedding

/-! Rational points have characteristic one in the given embedding. -/
namespace EPI.Incidence.Coble.CurveEuler
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open CategoryTheory CategoryTheory.Limits
variable [X.Over (Spec (.of K))]
variable {M N : X.Modules} {a b c : ℤ} {d : ℕ}

theorem at_point (f : SpecOf K ⟶ X) [IsClosedImmersion f]
    (w : f ≫ X ↘ Spec (.of K) = 𝟙 _) : Value K f.ker.pushforwardSubscheme 1 1 := by
  let : (SpecOf K).Over (Spec (.of K)) := ⟨𝟙 _⟩
  apply on_image f w
  have p : Function.Bijective (baseRingToGlobalSections K (SpecOf K)) := by
    have r : baseRingToGlobalSections K (SpecOf K) = (Scheme.ΓSpecIso (.of K)).inv.hom := by
      unfold baseRingToGlobalSections
      change ((Scheme.ΓSpecIso (.of K)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of K)))).hom = _
      rw [Scheme.Hom.id_appTop,Category.comp_id]
    rw [r]
    exact ConcreteCategory.bijective_of_isIso _
  have h : Module.finrank K (Cohomology (O (SpecOf K)) 0) = 1 :=
    (finrank_cohomology_zero_trivial_eq_one_iff_bijective K).mpr p
  have v (i : ℕ) : Subsingleton (Cohomology (O (SpecOf K)) (i+1)) :=
    subsingleton_cohomology_succ_of_isAffine _ i
  constructor
  · rintro (_|i)
    · exact Module.finite_of_finrank_pos (by rw [h]; decide)
    · infer_instance
  · rintro (_|i) hi
    · omega
    exact v i
  rw [eulerCharBelow_two,h,Module.finrank_zero_of_subsingleton]
  norm_num

end
end EPI.Incidence.Coble.CurveEuler
