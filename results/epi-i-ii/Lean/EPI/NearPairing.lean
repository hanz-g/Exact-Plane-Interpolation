import EPI.NearLists

/-! Dot product of the shifted retained marks with the effective local
orders. At an omitted triple the three effective orders also vanish. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine

open EPI.Endpoint EPI.Collision
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]
  (u : J ⊕ I → K × K) (n b : J → ℕ) (q : I → Cluster K)
  (w y : I → Orders) (keep : I → Bool)

def localC : J ⊕ I → ℕ := Sum.elim (fun j => (n j+1)*b j) (fun i => price (w i) (y i))

def localE : J ⊕ I → ℕ := Sum.elim (fun j => b j ^ 2) (fun i => energy (y i))

theorem sumE : (∑ i, localE b y i) = normSq (vector b y) := by
  rw [Fintype.sum_sum_type,new_energy]
  rfl

omit [Fintype I] in
theorem one_pair (e : Supported y keep) (i : I) :
    (∑ j, tuple (shiftMarks w keep i) j * tuple (y i) j) = price (w i) (y i) := by
  cases h : keep i with
  | true =>
    simp [tuple,shiftMarks,combine,h,price,Fin.sum_univ_succ,add_assoc]
  | false =>
    have j := e i h
    have l : (y i).p = 0 ∧ (y i).q = 0 ∧ (y i).r = 0 := by unfold near at j;omega
    simp [tuple,shiftMarks,combine,h,price,Fin.sum_univ_succ,l.1,l.2.1,l.2.2]

theorem sumC (e : Supported y keep) :
    (∑ i, localC n b w y i) = product (vector (above n) (shiftMarks w keep)) (vector b y) := by
  simp only [Criteria.product,vector,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Sum.elim_inl,Sum.elim_inr,one_pair w y keep e]
  rfl

theorem cauchy (e : Supported y keep) :
    (∑ i, localC n b w y i)^2 ≤
      normSq (vector (above n) (shiftMarks w keep)) * ∑ i, localE b y i := by
  rw [sumC _ _ _ _ _ e,sumE]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

end
end EPI.Adjoint.Near
