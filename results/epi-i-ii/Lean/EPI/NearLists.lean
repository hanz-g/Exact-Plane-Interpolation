import EPI.NearLocal

/-! One ideal for each proper center, including those with three further
marks. Compare the intersection and local lengths to the original plane data. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine

open EPI.Endpoint EPI.Collision
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]
  (u : J ⊕ I → K × K) (n b : J → ℕ) (q : I → Cluster K)
  (w y : I → Orders) (keep : I → Bool)

def ideals : J ⊕ I → Ideal (R K) :=
  Sum.elim (fun j => markedIdeal (u (.inl j)) ^ n j) (fun i => node (q i) (u (.inr i)) (w i))

omit [CharZero K] [Fintype I] [Fintype J] in
theorem supports (t : J ⊕ I) : AtPoint (u t) (ideals u n q w t) := by
  cases t with
  | inl j => exact ⟨n j, le_rfl⟩
  | inr i => exact support _ _ _

omit [Fintype I] [Fintype J] in
theorem actual_system (d : ℕ) :
    sections (⨅ t, ideals u n q w t) (d+1) = planeSystem u n q d w := by
  ext f
  rw [mem_sections,cut,polynomial_range,mem_restrictTotalDegree,Ideal.mem_iInf,
    mem_planeSystem,Sum.forall]
  simp only [ideals,Sum.elim_inl,Sum.elim_inr,node_iff]

omit [CharZero K] in
theorem actual_length (h : ∀ i, near (w i) ≤ (w i).l+1) :
    (∑ t, colength (ideals u n q w t)) = jetLength (vector n w) := by
  rw [Fintype.sum_sum_type,new_length,jetLength]
  simp only [ideals,Sum.elim_inl,Sum.elim_inr,length_formula _ _ _ (h _)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => quotient_length _ _

theorem feasible_initial (a : PlaneNef (above n) q (shiftMarks w keep) keep u) (i : I) :
    near (w i) ≤ (w i).l+1 := by
  have e := a.exceptional i
  simp only [near,shiftMarks,combine] at e ⊢
  omega

end
end EPI.Adjoint.Near
