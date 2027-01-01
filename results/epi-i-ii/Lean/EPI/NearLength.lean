import EPI.NearStep

/-! Length of the cluster ideal for compatible orders. One extra direction
condition on the first row is allowed because that row then vanishes. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)
variable (p : K × K) (w : Orders)

theorem zero_directions (h : near w = 0) : node o p w = markedIdeal p ^ w.l := by
  have e : w.p = 0 ∧ w.q = 0 ∧ w.r = 0 := by unfold near at h;omega
  ext f
  rw [node_iff,withOrders]
  simp [Orders.cutoff,e.1,e.2.1,e.2.2]
  omega

theorem up_smaller (w : Orders) (a : 0 < near w) : near w.up < near w := by
  simp only [near,Orders.up] at *
  omega

theorem length_formula (a : near w ≤ w.l+1) : colength (node o p w) = charges w := by
  induction w using WellFounded.induction (measure (fun v : Orders => near v)).wf with
  | h w ih =>
    by_cases h : near w = 0
    · rw [zero_directions o p w h,colength,quotient_length]
      have e : w.p = 0 ∧ w.q = 0 ∧ w.r = 0 := by unfold near at h;omega
      simp [charges,e.1,e.2.1,e.2.2,show tri 0 = 0 by rfl]
    have j := up_smaller w (Nat.pos_of_ne_zero h)
    have i := ih w.up j (by simp only [Orders.up] at *;omega)
    have l := length_step o p w
    have b := charges_step w
    omega

end
end EPI.Adjoint.Near
