import EPI.NearOrders

/-! Divide the four valuation inequalities by an actual polynomial. The
ordinary and three directional residuals are simultaneously exact. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)
variable (p : K × K) (w : Orders)
variable (v : Orders)

def rest (w v : Orders) (u : ℕ) : Orders :=
  ⟨w.l-u, w.p+u-v.p,w.q+u-v.q,w.r+u-v.r⟩

theorem floor_weight (a : Weight 0 n f) :
    Weight l (n+(m-n)) f ↔ Weight l m f := by
  rcases le_total n m with h|h
  · rw [Nat.add_sub_of_le h]
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  exact iff_of_true (a.higher _) ((a.higher _).mono h)

theorem residual_weight {r s t : ℕ} (a : Weight 0 (n-s) f) :
    Weight l (n+r-t) f ↔ Weight l ((n-s)+(r+min n s-t)) f := by
  rw [show r+min n s-t = n+r-t-(n-s) by omega,floor_weight a]

theorem residual_eq (h : Values o p v f) :
    residualIdeal (node o p w) f = node o p (rest w v (min w.l v.l)) := by
  obtain ⟨i,j,k,t⟩ := h
  ext g
  rw [residual_iff,mem_node,mem_node,map_mul,i.cancel (Or.inl rfl),
    j.cancel (Or.inr (primeA o)),k.cancel (Or.inr (primeB o)),t.cancel (Or.inr (primeD o))]
  simp only [rest,show w.l-min w.l v.l = w.l-v.l by omega]
  exact and_congr_right fun a =>
    and_congr (residual_weight a) (and_congr (residual_weight a) (residual_weight a))

theorem step (i : ℕ) (a : i < w.l) :
    (rest w v (i+1)).up = rest w v i := by
  simp only [Orders.up,rest,Orders.mk.injEq]
  omega

end
end EPI.Adjoint.Near
