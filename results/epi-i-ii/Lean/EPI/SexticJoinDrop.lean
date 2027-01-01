import EPI.SexticRayConic

/-! Remove the full forced power of a joining line at once, preserving
all the off-line simple point conditions. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

theorem peel (a : area p q r ≠ 0) (e : n ≤ i+j) (k : ℕ)
    (h : f.totalDegree ≤ n+k) (u : f ∈ markedIdeal p ^ (i+k))
    (v : f ∈ markedIdeal q ^ (j+k)) :
    ∃ g, f = eqn p q ^ k * g ∧ g.totalDegree ≤ n ∧
         g ∈ markedIdeal p ^ i ∧ g ∈ markedIdeal q ^ j := by
  induction k generalizing f with
  | zero => exact ⟨f,by simp,h,u,v⟩
  | succ k ih =>
    obtain ⟨w,rfl⟩ := PlaneLine.forced (neq a) u v (by omega)
    obtain ⟨g,rfl,d,l,m⟩ := ih (decrease a h)
      (PlaneLine.drop (neq a) u) (PlaneLine.drop_right (neq a) v)
    exact ⟨g,by rw [pow_succ',mul_assoc],d,l,m⟩

theorem off_power (a : area p q r ≠ 0) (k : ℕ) :
    eqn p q ^ k * f ∈ markedIdeal r ↔ f ∈ markedIdeal r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact Iff.trans (by simpa using off (f:=eqn p q ^ k * f) a 1) ih

theorem add_power (h : f ∈ markedIdeal p ^ i) (u : g ∈ markedIdeal p) (k : ℕ) :
    g ^ k * f ∈ markedIdeal p ^ (i+k) := by
  rw [Nat.add_comm,pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow u _) h

end Sextic

end
end EPI.Quartet
