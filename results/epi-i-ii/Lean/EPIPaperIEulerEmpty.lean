import EPIPaperIEulerTransfer

/-! An empty support has zero cohomology. Disjoint unions therefore contribute no intersection term. -/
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

theorem empty_value [IsEmpty X] : Value K M 0 0 := by
  have h := subsingleton_cohomology_of_isEmpty M
  refine ⟨fun i => ?_,fun i _ => h i,?_⟩
  · infer_instance
  rw [eulerCharBelow_two,Module.finrank_zero_of_subsingleton,
    Module.finrank_zero_of_subsingleton]
  norm_num

theorem top_empty : Value K (⊤ : X.IdealSheafData).pushforwardSubscheme 0 0 := by
  apply (on_subscheme _).mpr
  let I : X.IdealSheafData := ⊤
  have : IsEmpty I.subscheme := by
    refine ⟨fun y => ?_⟩
    have u := I.range_subschemeι.le (Set.mem_range_self y)
    have t := (I.mem_support_iff_stalkIdeal_ne_top _).mp u
    exact t (stalkIdeal_top _)
  exact empty_value

theorem disjoint_add {I J : X.IdealSheafData} (h : I ⊔ J = ⊤)
    (m : Value K I.pushforwardSubscheme (d+1) a)
    (n : Value K J.pushforwardSubscheme (d+1) b) (hd : d ≤ 1) :
    Value K (I ⊓ J).pushforwardSubscheme (d+1) (a+b) := by
  have v : Value K (I ⊔ J).pushforwardSubscheme d 0 := by
    rw [h]
    exact top_empty.weaken (Nat.zero_le _)
  simpa only [sub_zero] using join m n v hd

end
end EPI.Incidence.Coble.CurveEuler
