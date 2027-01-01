import EPI.CriteriaOdd

/-! The actual clipped lists used at the plane endpoints. Coordinates of
order zero are preserved. Squared norms are integral, including at the endpoints. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision
variable {K I J D : Type*} [Field K] [Fintype I] [Fintype J] [Fintype D]
  (n : J → ℕ) (q : I → Cluster K) (w y : I → Orders)

def normSq (x : D → ℕ) := ∑ i, x i ^ 2
def total (x : D → ℕ) := ∑ i, x i

def vector : Labels J I → ℕ :=
  Sum.elim n (fun x => tuple (w x.1) x.2)

theorem length_identity (x : D → ℕ) : 2*jetLength x = normSq x + total x := by
  rw [jetLength,normSq,total,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [tri_double]
  ring

theorem new_length :
    jetLength (vector n w) = jetLength n + ∑ i, charges (w i) := by
  simp only [jetLength,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,vector,
    Sum.elim_inl,Sum.elim_inr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [tuple,charges,Fin.sum_univ_succ,add_assoc]

theorem old_energy :
    normSq (totalWeight n q) = normSq n + ∑ i, original (q i).v := by
  simp only [normSq,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,totalWeight]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Diagram.w,weights,original,Fin.sum_univ_succ,add_assoc]

theorem new_energy :
    normSq (vector n w) = normSq n + ∑ i, energy (w i) := by
  simp only [normSq,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,vector,
    Sum.elim_inl,Sum.elim_inr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [tuple,energy,Fin.sum_univ_succ,add_assoc]

theorem joint_energy :
    normSq (vector n w + vector n y) =
      4*normSq n + ∑ i, energy (combine (w i) (y i)) := by
  simp only [normSq,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,vector,Pi.add_apply,
    Sum.elim_inl,Sum.elim_inr,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  apply Finset.sum_congr rfl
  intro i _
  simp [tuple,energy,combine,Fin.sum_univ_succ,add_assoc]

end
end EPI.Quartet.Criteria
