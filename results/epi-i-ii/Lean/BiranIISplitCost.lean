import BiranIICorners

/-! The two recursive budgets for an arbitrary-defect replacement.
    L_i is the k_i condition and H_i is the (k_i+1) condition. -/
namespace BiranII
open Module
noncomputable section
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
  (L H : ι → Submodule K V) (a b : ι → ℤ)

def faceSpace (J : Finset ι) (W : Submodule K V) (I : Finset ι) :=
  W ⊓ common (fun i => if i ∈ J then H i else L i) I

def faceBudget (W : Submodule K V) (I : Finset ι) (t : ℤ) : Prop :=
  ∀ J ⊆ I, (finrank K (faceSpace L H J W I) : ℤ) +
    (∑ j ∈ I \ J, a j) + ∑ j ∈ J, b j ≤ t

variable {I J : Finset ι} {i : ι} {W : Submodule K V} {t : ℤ}

theorem lower_budget (hi : i ∉ I) (h : faceBudget L H a b W (insert i I) t) :
    faceBudget L H a b (W ⊓ L i) I (t - a i) := by
  intro J hJ
  have e : i ∉ J := fun u => hi (hJ u)
  have f : i ∉ I \ J := fun u => hi (Finset.sdiff_subset u)
  have g := h J (hJ.trans (Finset.subset_insert _ _))
  rw [faceSpace,common_insert,ite_eq_right e,Finset.insert_sdiff_of_notMem I e,
    Finset.sum_insert f] at g
  rw [faceSpace,inf_assoc,inf_comm (L i)]
  omega

theorem upper_budget (hi : i ∉ I) (h : faceBudget L H a b W (insert i I) t) :
    faceBudget L H a b (W ⊓ H i) I (t - b i) := by
  intro J hJ
  have e : i ∉ J := fun u => hi (hJ u)
  have f : i ∉ I \ J := fun u => hi (Finset.sdiff_subset u)
  have g := h (insert i J) (Finset.insert_subset_insert _ hJ)
  have he : common (fun j => if j ∈ insert i J then H j else L j) I =
      common (fun j => if j ∈ J then H j else L j) I := by
    ext x
    rw [mem_common,mem_common]
    refine forall_congr' fun j => ?_
    apply forall_congr'
    intro hj
    have ne : j ≠ i := fun q => hi (q ▸ hj)
    simp only [Finset.mem_insert,or_iff_right ne]
  rw [faceSpace,common_insert,ite_eq_left (Finset.mem_insert_self _ _),he,
    Finset.insert_sdiff_insert,Finset.sdiff_insert,Finset.erase_eq_of_notMem f,
    Finset.sum_insert e] at g
  rw [faceSpace,inf_assoc,inf_comm (H i)]
  omega

end
end BiranII
