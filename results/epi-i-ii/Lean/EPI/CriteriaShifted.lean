import EPI.CriteriaRetained

/-! The square of the second nef norm uses exactly the number of retained
blow-ups, including retained zero coordinates. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  (n : J → ℕ) (q : I → Cluster K) (w : I → Orders) (keep : I → Bool)

theorem above_norm :
    normSq (above n) = normSq n + 2 * total n + Fintype.card J := by
  have h (j : J) : above n j ^ 2 = n j ^ 2 + 2*n j + 1 := by unfold above; ring
  simp [normSq,total,h,Finset.sum_add_distrib,Finset.mul_sum]

theorem new_mass :
    total (vector n w) = total n + ∑ i, mass (w i) := by
  simp only [total,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,vector,
    Sum.elim_inl,Sum.elim_inr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [tuple,mass,near,Fin.sum_univ_succ,add_assoc]

theorem true_sum :
    (∑ i, (keep i).toNat) = (Finset.univ.filter (fun i => keep i = true)).card := by
  classical
  have h (i : I) : (keep i).toNat = if keep i = true then 1 else 0 := by
    cases keep i <;> rfl
  simp only [h,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

theorem shifted_norm (a : Supported w keep) :
    normSq (vector (above n) (shiftMarks w keep)) =
      normSq (vector n w) + 2 * total (vector n w) + count J keep := by
  rw [new_energy,new_energy,new_mass,above_norm,count,← true_sum]
  simp only [adjacent w keep a,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one]
  ring

end
end EPI.Quartet.Criteria
