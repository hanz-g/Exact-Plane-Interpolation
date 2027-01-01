import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! Exact support of finite weighted products and intersections. A
zero exponent contributes no support. No comparison of the ideals is used. -/

open AlgebraicGeometry
open scoped BigOperators

namespace EPI.SchemeWeightedIdealSupport

universe u v
noncomputable section
variable {X : Scheme.{u}} {ι : Type v} (I : ι → X.IdealSheafData) (n : ι → ℕ)

def activeSupport (s : Finset ι) : Set X :=
  {x | ∃ i ∈ s, n i ≠ 0 ∧ x ∈ (I i).support}

private theorem support_inf_eq_union (A B : X.IdealSheafData) :
    ((A ⊓ B).support : Set X) = (A.support : Set X) ∪ (B.support : Set X) := by
  have hMul : A * B ≤ A ⊓ B := Scheme.IdealSheafData.le_def.mpr fun U => by
    change A.ideal U * B.ideal U ≤ A.ideal U ⊓ B.ideal U
    exact Ideal.mul_le_inf
  apply Set.Subset.antisymm
  · calc
      ((A ⊓ B).support : Set X) ⊆ ((A * B).support : Set X) :=
        Scheme.IdealSheafData.support_antitone hMul
      _ = (A.support : Set X) ∪ (B.support : Set X) := by
        rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
  · exact Set.union_subset
      (Scheme.IdealSheafData.support_antitone (show A ⊓ B ≤ A from inf_le_left))
      (Scheme.IdealSheafData.support_antitone (show A ⊓ B ≤ B from inf_le_right))

private theorem mem_support_pow {A : X.IdealSheafData} (k : ℕ) (x : X) :
    x ∈ ((A ^ k).support : Set X) ↔ k ≠ 0 ∧ x ∈ (A.support : Set X) := by
  cases k <;> simp

private theorem activeSupport_insert [DecidableEq ι] (i : ι) (s : Finset ι) :
    activeSupport I n (insert i s) =
      (((I i) ^ n i).support : Set X) ∪ activeSupport I n s := by
  ext x
  change (∃ j ∈ insert i s, n j ≠ 0 ∧ x ∈ (I j).support) ↔
    x ∈ (((I i) ^ n i).support : Set X) ∨ (∃ j ∈ s, n j ≠ 0 ∧ x ∈ (I j).support)
  rw [mem_support_pow]
  constructor
  · rintro ⟨j, hj, hn, hx⟩
    rcases Finset.mem_insert.mp hj with hji | hjs
    · subst j
      exact Or.inl ⟨hn, hx⟩
    · exact Or.inr ⟨j, hjs, hn, hx⟩
  · rintro (⟨hn, hx⟩ | ⟨j, hj, hn, hx⟩)
    · exact ⟨i, Finset.mem_insert_self _ _, hn, hx⟩
    · exact ⟨j, Finset.mem_insert.mpr (Or.inr hj), hn, hx⟩

theorem support_finset_product_powers (s : Finset ι) :
    (((∏ i ∈ s, I i ^ n i).support) : Set X) = activeSupport I n s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [activeSupport]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup,
      ih, activeSupport_insert]

theorem support_finset_intersection_powers (s : Finset ι) :
    ((s.inf (fun i => I i ^ n i)).support : Set X) = activeSupport I n s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [activeSupport]
  | insert i s _hi ih =>
    rw [Finset.inf_insert, support_inf_eq_union, ih, activeSupport_insert]

/-- Exact finite arbitrary-weight support, also when all weights vanish
or the index type is empty. -/
theorem support_iInf_powers [Fintype ι] :
    ((iInf (fun i => I i ^ n i)).support : Set X) =
      {x | ∃ i, n i ≠ 0 ∧ x ∈ (I i).support} := by
  classical
  let F : ι → X.IdealSheafData := fun i => I i ^ n i
  have hFin : (Finset.univ : Finset ι).inf F = iInf F := by
    apply le_antisymm
    · exact le_iInf fun i => Finset.inf_le (f := F) (Finset.mem_univ i)
    · exact Finset.le_inf fun i _ => iInf_le F i
  change ((iInf F).support : Set X) = _
  rw [← hFin]
  exact (support_finset_intersection_powers I n Finset.univ).trans (by
    ext x
    simp [activeSupport])

end
end EPI.SchemeWeightedIdealSupport
