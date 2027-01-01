import EPI.NearPayment

/-! The local dual bound on the blow-up with three distinct marked
directions. Both halves minimize at one index. Their traces therefore
have the required bound for an effective vector on the same polynomial. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)
variable (p : K × K) (w : Orders)

theorem local_node (c : near w ≤ w.l+1) (h : f ≠ 0) :
    ∃ e, f ∈ node o p e ∧ (near w = 0 → near e = 0) ∧
      LocalBound p (node o p w) f (price w e) (energy e) := by
  obtain ⟨v,t⟩ := values_exist o p h
  obtain ⟨a,b,s⟩ := split_exists w v
  obtain ⟨i,iv,x,y⟩ := s.minimum
  have r := compatible o p v t
  refine ⟨take w v i,(feasible o p _ v t).mpr (take_feasible r iv),take_zero,
    node o p a,node o p b,support ..,support ..,?_,?_⟩
  · intro u j v k
    rw [← s.merge]
    exact product_mem o p a b j k
  obtain ⟨ea,eb⟩ := s.compatible_parts c
  have ma := trace_at o p a v t ea i x
  have mb := trace_at o p b v t eb i y
  have l := s.sum r iv
  unfold cost at l
  omega

end
end EPI.Adjoint.Near
