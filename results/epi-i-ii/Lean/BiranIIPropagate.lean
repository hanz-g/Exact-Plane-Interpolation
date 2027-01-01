import BiranIISplitCost

/-! A family of single-centre inequalities on every finite list of
    subspaces implies the full simultaneous upper bound. -/
namespace BiranII
open Module
noncomputable section
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {X : ι → Type*} (L H : ι → Submodule K V) (a b : ι → ℤ)
  (D : ∀ i, X i → Submodule K V)

def faceTest (i : ι) (W : Submodule K V) (x : X i) : Prop :=
  (finrank K (W ⊓ D i x : Submodule K V) : ℤ) ≤
    max ((finrank K (W ⊓ L i : Submodule K V) : ℤ) + a i)
      ((finrank K (W ⊓ H i : Submodule K V) : ℤ) + b i)

def canChoose (i : ι) : Prop :=
  ∀ (γ : Type) [Fintype γ], ∀ W : γ → Submodule K V, ∃ x : X i,
    ∀ j, faceTest L H a b D i (W j) x

def chosen (x : ∀ i, X i) (I : Finset ι) : Submodule K V :=
  common (fun i => D i (x i)) I

variable [DecidableEq ι]

theorem chosen_insert (x : ∀ i, X i) (I : Finset ι) (i : ι) (y : X i) (hi : i ∉ I) :
    chosen D (Function.update x i y) (insert i I) = chosen D x I ⊓ D i y := by
  unfold chosen
  rw [common_insert,Function.update_self]
  congr 1
  ext v
  rw [mem_common,mem_common]
  refine forall_congr' fun j => ?_
  apply forall_congr'
  intro hj
  have ne : j ≠ i := fun q => hi (q ▸ hj)
  rw [Function.update_of_ne ne]

theorem budget_propagate [∀ i, Nonempty (X i)] (h : ∀ i, canChoose L H a b D i)
    (I : Finset ι) :
    ∀ (γ : Type) [Fintype γ], ∀ (W : γ → Submodule K V) (t : γ → ℤ),
      (∀ j, faceBudget L H a b (W j) I (t j)) →
      ∃ x : ∀ i, X i, ∀ j, (finrank K (W j ⊓ chosen D x I : Submodule K V) : ℤ) ≤ t j := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro γ _ W t hW
    refine ⟨fun i => Classical.choice (inferInstance : Nonempty (X i)),fun j => ?_⟩
    have g := hW j ∅ (Finset.empty_subset _)
    rw [faceSpace,common_empty,inf_top_eq,Finset.empty_sdiff,Finset.sum_empty,
      Finset.sum_empty,add_zero,add_zero] at g
    rw [chosen,common_empty,inf_top_eq]
    exact g
  | @insert i I hi ih =>
    intro γ _ W t hW
    let W' := Sum.elim (fun j => W j ⊓ L i) (fun j => W j ⊓ H i)
    let t' := Sum.elim (fun j => t j - a i) (fun j => t j - b i)
    have hw : ∀ j, faceBudget L H a b (W' j) I (t' j) := by
      rintro (j|j)
      · exact lower_budget L H a b hi (hW j)
      · exact upper_budget L H a b hi (hW j)
    obtain ⟨x,hx⟩ := ih (γ ⊕ γ) W' t' hw
    obtain ⟨u,hu⟩ := h i γ (fun j => W j ⊓ chosen D x I)
    refine ⟨Function.update x i u,fun j => ?_⟩
    rw [chosen_insert D x I i u hi,← inf_assoc]
    refine (hu j).trans (max_le ?_ ?_)
    · rw [inf_right_comm]
      exact (le_sub_iff_add_le.mp (hx (.inl j)))
    · rw [inf_right_comm]
      exact (le_sub_iff_add_le.mp (hx (.inr j)))

end
end BiranII
