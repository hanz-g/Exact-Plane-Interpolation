import EPIPaperICommonLatticeEuler

/-! A single explicit plane translation makes all four corners effective. No vanishing for an arbitrary fat point system enters the argument. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}


theorem euler_add (u : Nonnegative A) (v : Nonnegative B) :
    euler (A+B) = euler A + euler B - 1 + pair A B := by
  have e := twice_euler (u.add v)
  rw [norm_add,Kdot,pair_add] at e
  have e₁ := twice_euler u
  have e₂ := twice_euler v
  unfold Kdot at e₁ e₂
  omega

theorem four (u : Nonnegative A) (v : Nonnegative B) (w : Nonnegative D) :
    euler (D+(A+B)) - euler (D+A) - euler (D+B) + euler D = pair A B := by
  rw [euler_add w (u.add v),euler_add w u,euler_add w v,euler_add u v,add_pair]
  ring

def plane (t : ℤ) : Div := (t,fun _ => 0)

theorem plane_nonneg {t : ℤ} (p : 0 ≤ t) : Nonnegative (plane t) :=
  ⟨p, fun _ => le_rfl⟩

theorem translated {K : Type*} [Field K] (v : Ten → K × K)
    {t : ℤ} (p : 0 ≤ t) (h : Nonnegative D) (r : 1 ≤ t + euler D) :
    Effective v (plane t + D) := by
  have w := plane_nonneg p
  apply effective_lower (w.add h).1
  have b := twice_euler (w.add h)
  rw [euler_add w h] at b
  have a := twice_euler w
  rw [k_formula,norm_formula] at a
  simp only [plane,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at a
  rw [show pair (plane t) D = t*D.1 by simp [pair,plane]] at b
  change 2 * euler (plane t) = _ at a
  nlinarith [mul_nonneg p h.1]

theorem corners {K : Type*} [Field K] (v : Ten → K × K)
    (u : Nonnegative A) (w : Nonnegative B) :
    ∃ D : Div, Nonnegative D ∧ Effective v D ∧ Effective v (D+A) ∧
      Effective v (D+B) ∧ Effective v (D+(A+B)) := by
  let t := max 1 (max (1 - euler A) (max (1 - euler B) (1 - euler (A+B))))
  have p : 0 ≤ t := by unfold t; omega
  refine ⟨plane t,plane_nonneg p,?_,translated v p u ?_,translated v p w ?_,
    translated v p (u.add w) ?_⟩
  · apply effective_lower (plane_nonneg p).1
    simp [norm_formula,k_formula,plane]
    nlinarith
  all_goals unfold t; omega

end
end EPI.Incidence.Coble.TwoWeights.Lattice
