import EPIPaperITwoSplitPoint

/-! Away from the marked intersection the scheme-theoretic union has exactly the stalk of a single projective line. -/
namespace EPI.Incidence.Coble.TwoBranches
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
variable {I J : X.IdealSheafData} {x : X}

theorem single_off (s : Pieces I (Line K)) (hx : x ∈ (I ⊓ J).support)
    (n : x ∉ J.support) : LinearStalk K (Stalk (I ⊓ J) x) := by
  have e : (I ⊓ J).stalkIdeal x = I.stalkIdeal x := by
    rw [stalk_inf, J.stalkIdeal_eq_top_of_notMem_support n, inf_top_eq]
  rw [mem_support_iff_stalkIdeal_ne_top,e,← mem_support_iff_stalkIdeal_ne_top] at hx
  obtain ⟨y,_,u⟩ := s.stalk hx
  exact ⟨y,Model.of_eq e u⟩

theorem Decomposition.off (s : Decomposition K I J) (hx : x ∈ (I ⊓ J).support)
    (n : x ∉ (I ⊔ J).support) : LinearStalk K (Stalk (I ⊓ J) x) := by
  by_cases u : x ∈ J.support
  · have v : x ∉ I.support := by
      intro h
      rw [support_sup] at n
      exact n ⟨h,u⟩
    rw [inf_comm] at hx ⊢
    exact single_off s.right hx v
  exact single_off s.left hx u

end
end EPI.Incidence.Coble.TwoBranches
