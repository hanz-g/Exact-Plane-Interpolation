import EPIPaperIEulerEmpty

/-! Any finite disjoint collection of unit contributions, including the empty family. -/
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

theorem separate_sum {α : Type*} [Fintype α] (I : α → X.IdealSheafData)
    (p : Pairwise fun i j => Disjoint (I i).support (I j).support)
    (h : ∀ i, Value K (I i).pushforwardSubscheme (d+1) 1) (hd : d ≤ 1) :
    Value K (⨅ i, I i).pushforwardSubscheme (d+1) (Fintype.card α : ℤ) := by
  classical
  have aux (s : Finset α) :
      Value K (⨅ i ∈ s, I i).pushforwardSubscheme (d+1) (s.card : ℤ) := by
    induction s using Finset.induction_on with
    | empty => simpa using
        (top_empty (K:=K) (X:=X)).weaken (Nat.zero_le (d+1))
    | insert i s hn ih =>
      have r : (s : Set α).Pairwise fun i j => Disjoint (I i).support (I j).support :=
        fun _ _ _ _ n => p n
      have e : I i ⊔ (⨅ j ∈ s, I j) = ⊤ := by
        rw [sup_eq_top_iff_disjoint_support,← prod_eq_iInf_of_pairwise_disjoint_support r,
          support_finset_prod,Finset.disjoint_sup_right]
        exact fun _ hj => p (fun e => hn (e.symm ▸ hj))
      rw [Finset.iInf_insert,Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,
        add_comm (s.card : ℤ)]
      exact disjoint_add e (h i) ih hd
  simpa using aux Finset.univ

end
end EPI.Incidence.Coble.CurveEuler
