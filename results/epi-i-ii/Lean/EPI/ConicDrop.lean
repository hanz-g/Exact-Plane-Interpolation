import EPI.ConicOrders

/-! Vanishing traces on a selected subset of the three lines give
simultaneous divisibility by their product, with no repeated factors. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

variable {h k : K} {n : ℕ}
namespace Trace

variable {l u : ℕ} {d : K}

def requireEdge (j u : ℕ) (s x h : K) :=
  if j ≤ u then fixedEdge s x h else 1

def checkEdge (j u : ℕ) (s x h : K) : R K →ₗ[K] Polynomial K :=
  if j ≤ u then (trace s x h).toLinearMap else 0

theorem divides_if (a : checkEdge j u s x h f = 0) :
    requireEdge j u s x h ∣ f := by
  unfold requireEdge
  split
  next t =>
    rw [checkEdge,ite_eq_left t] at a
    exact divides a
  exact one_dvd _

theorem preserve (xy : x ≠ y) (a : checkEdge j u s x h (requireEdge j l s y k*f) = 0) :
    checkEdge j u s x h f = 0 := by
  by_cases e : j ≤ u
  · rw [checkEdge,ite_eq_left e] at a ⊢
    change trace s x h _ = 0 at a
    rw [map_mul,mul_eq_zero] at a
    refine a.resolve_left ?_
    unfold requireEdge
    split
    · exact distinct xy _ _ _
    rw [map_one]
    exact one_ne_zero
  rw [checkEdge,ite_eq_right e,LinearMap.zero_apply]

def extra (v : Diagram) (j : ℕ) (s x y z h : K) :=
  requireEdge j v.p s x 0*(requireEdge j v.q s y 0*requireEdge j v.r s z h)

theorem extra_dvd (hx : x ≠ y) (hy : x ≠ z) (hz : y ≠ z)
    (a : checkEdge j v.p s x 0 f = 0) (b : checkEdge j v.q s y 0 f = 0)
    (c : checkEdge j v.r s z h f = 0) : extra v j s x y z h ∣ f := by
  obtain ⟨g,rfl⟩ := divides_if a
  have b' := preserve hx.symm b
  have c' := preserve hy.symm c
  obtain ⟨g',rfl⟩ := divides_if b'
  obtain ⟨g'',e⟩ := divides_if (preserve hz.symm c')
  exact ⟨g'',by rw [e,extra,mul_assoc,mul_assoc]⟩

theorem decrement (j u : ℕ) (s x h : K) :
    fixedEdge s x h^(u-(j+1))*requireEdge (j+1) u s x h = fixedEdge s x h^(u-j) := by
  unfold requireEdge
  split
  · rw [← pow_succ,show u-(j+1)+1 = u-j by omega]
  · rw [mul_one,show u-(j+1) = u-j by omega]

end Trace

end
end EPI.Quartet.Conic
