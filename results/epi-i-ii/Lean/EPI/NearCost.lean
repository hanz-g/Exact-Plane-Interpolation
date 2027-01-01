import EPI.NearBalance

/-! Residual lengths have nondecreasing increments. Each comparison of
balanced totals implies both comparisons of the individual halves. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine

variable {w v a b : Orders} {i j n : ℕ}

def cost (a v : Orders) (i : ℕ) := charges (rest a v i)

theorem gained (p v i : ℕ) :
    tri (p+(i+1)-v) = tri (p+i-v) + (p+(i+1)-v) := by
  rw [← tri_drop (p+(i+1)-v),show p+(i+1)-v-1 = p+i-v by omega]

theorem increment (a v : Orders) (i : ℕ) :
    cost a v (i+1) + (a.l-i) = cost a v i + slopes a v (i+1) := by
  have h := tri_drop (a.l-i)
  rw [show a.l-i-1 = a.l-(i+1) by omega] at h
  simp only [cost,charges,rest,slopes,near,gained]
  omega

theorem slopes_mono (a v : Orders) : Monotone (slopes a v) := by
  intro i j h
  simp only [slopes,near,rest]
  omega

theorem compare {x y u z : ℕ} (p : Balanced x y) (q : Balanced u z) (h : x+y ≤ u+z) :
    x ≤ u ∧ y ≤ z := by
  unfold Balanced at p q
  omega

theorem Split.central (p : Split w v a b) (i : ℕ) : Balanced (a.l-i) (b.l-i) := by
  have h := p.center
  unfold Balanced at *
  omega

theorem Split.starts (p : Split w v a b) : Balanced (near a) (near b) := by
  have h := p.every (near v)
  simp only [slopes,near,rest,Balanced] at h ⊢
  omega

theorem Split.compatible_parts (p : Split w v a b) (e : near w ≤ w.l+1) :
    near a ≤ a.l+1 ∧ near b ≤ b.l+1 := by
  have h := p.starts
  have t := p.center
  rw [← p.merge] at e
  unfold Balanced at *
  simp only [near,combine] at *
  omega

end
end EPI.Adjoint.Near
