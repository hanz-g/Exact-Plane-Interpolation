import EPIPaperIEulerDisjoint

/-! The trivial sheaf on the reference projective line has Euler characteristic one. -/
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

theorem reference (K : Type u) [Field K] : Value K (O (projectiveLine K)) 1 1 := by
  refine ⟨fun i => projectiveLine.finite_cohomology K _ i, ?_, ?_⟩
  · rintro (_|i) h
    · omega
    exact projectiveLine.subsingleton_cohomology_succ_trivial K i
  · unfold O
    rw [eulerCharBelow_trivial_eq_one_sub_genus_of_surjective K
      (projectiveLine.bijective_baseRingToGlobalSections K).2,projectiveLine.genus_eq_zero]
    norm_num

end
end EPI.Incidence.Coble.CurveEuler
