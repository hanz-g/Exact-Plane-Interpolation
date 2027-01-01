import EPI.NearUnload

/-! Balance the two rounded halves at every residual order. Each odd
coordinate starts contributing its extra unit at one threshold. Their
three zero-one incidence functions are totally ordered. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine

def extra (w v k : ℕ) := ((w+1)/2+k-v) - (w/2+k-v)

theorem extra_le (w v k : ℕ) : extra w v k ≤ 1 := by unfold extra;omega

theorem extra_mono (w v : ℕ) : Monotone (extra w v) := by
  intro i j e
  unfold extra
  omega

def Earlier (x y : ℕ → ℕ) := ∀ k, x k ≤ y k

theorem chain (a b v w : ℕ) : Earlier (extra a v) (extra b w) ∨
    Earlier (extra b w) (extra a v) := by
  by_contra! h
  obtain ⟨i,r⟩ := not_forall.mp h.1
  obtain ⟨j,s⟩ := not_forall.mp h.2
  have p := extra_le a v i
  have q := extra_le b w j
  rcases le_total i j with l|l
  · have u := extra_mono a v l
    omega
  have u := extra_mono b w l
  omega

def Between (x y z : ℕ → ℕ) :=
  (Earlier x y ∧ Earlier y z) ∨ (Earlier z y ∧ Earlier y x)

theorem median {x y z : ℕ → ℕ} (a : Earlier x y ∨ Earlier y x)
    (b : Earlier y z ∨ Earlier z y) (c : Earlier x z ∨ Earlier z x) :
    Between y x z ∨ Between x y z ∨ Between x z y := by
  unfold Between
  tauto

theorem signs {x y z : ℕ → ℕ} (m : Between x y z)
    (a : ∀ k, x k ≤ 1) (b : ∀ k, z k ≤ 1) (k : ℕ) :
    y k ≤ x k + z k ∧ x k + z k ≤ y k + 1 := by
  specialize a k
  specialize b k
  rcases m with ⟨p,q⟩|⟨p,q⟩ <;> specialize p k <;> specialize q k <;> omega

end
end EPI.Adjoint.Near
