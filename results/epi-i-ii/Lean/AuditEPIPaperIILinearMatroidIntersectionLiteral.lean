import EPIPaperIILinearMatroidIntersection
namespace EPI.Matching.LinearMatroidIntersection.Literal
open Finset Module
open EPI.Matching.LinearMatroidIntersection
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w r s
variable {P : Type u} [Fintype P] [DecidableEq P]
variable (K : Type v) [Field K] {V : Type w} [AddCommGroup V] [Module K V]
variable (L : Type r) [Field L] {W : Type s} [AddCommGroup W] [Module L W]

/-- Literal printed min/max, on arbitrary finite actual families of vectors. -/
theorem literal_actual_linear_matroid_intersection (v : P → V) (w : P → W) :
    ∃ m : ℕ,
      IsGreatest {n : ℕ | ∃ A : Finset P,
        n = A.card ∧ LinearIndependent K (fun i : A => v i.val) ∧
          LinearIndependent L (fun i : A => w i.val)} m ∧
      IsLeast (Set.range (fun T : Finset P =>
        Module.finrank K (Submodule.span K (Set.range (fun i : T => v i.val))) +
        Module.finrank L (Submodule.span L (Set.range (fun i : ↥(univ \ T : Finset P) => w i.val))))) m := by
  obtain ⟨A,T,hA₁,hA₂,hEq,hMax,hMin⟩ := linear_matroid_intersection K L v w
  refine ⟨A.card,?_,?_⟩
  · refine ⟨⟨A,rfl,hA₁,hA₂⟩,?_⟩
    rintro _ ⟨B,rfl,hB₁,hB₂⟩
    exact hMax B hB₁ hB₂
  · change IsLeast (Set.range (fun T : Finset P =>
      rosterRank K v T + rosterRank L w (univ \ T))) A.card
    refine ⟨⟨T,hEq.symm⟩,?_⟩
    rintro _ ⟨U,rfl⟩
    exact hMin U

end
end EPI.Matching.LinearMatroidIntersection.Literal
