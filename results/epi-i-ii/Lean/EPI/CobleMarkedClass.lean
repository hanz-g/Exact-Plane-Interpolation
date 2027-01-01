import EPI.CobleFactor

/-! The adjunction bound already forces any irreducible sextic with these ten double points to have the exact marked class. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

theorem forced_J (d : 0 ≤ a.1) (l : a.1 ≤ 6) (m : ∀ i, 2 ≤ a.2 i)
    (h : -2 ≤ norm a + Kdot a) : a = J := by
  let e (i : Ten) := (a.2 i)^2 - a.2 i
  have w (i : Ten) : 2 ≤ e i := by unfold e; nlinarith [m i]
  have t : 20 ≤ ∑ i, e i := by
    simpa [Ten] using (sum_le_sum (s:=univ) (fun i _ => w i))
  have q : ∑ i, e i ≤ a.1^2 - 3*a.1 + 2 := by
    rw [norm_formula,k_formula] at h
    unfold e
    rw [sum_sub_distrib]
    omega
  have y : a.1 = 6 := by
    by_contra z
    have : a.1 ≤ 5 := by omega
    nlinarith
  rw [y] at q
  have x : ∑ i : Ten, (2:ℤ) = ∑ i, e i := by
    have u : ∑ _i : Ten, (2:ℤ) = 20 := by simp [Ten]
    omega
  have r := (Finset.sum_eq_sum_iff_of_le (s:=univ) (fun i _ => w i)).mp x
  refine Prod.ext y (funext fun i => ?_)
  have z := r i (mem_univ _)
  unfold e at z
  change a.2 i = 2
  nlinarith [m i]

theorem Actual.sextic [IsAlgClosed K] (u : Actual v a f) (inj : Function.Injective v)
    (h : Prime f) (l : f*j ∈ sections v J) (p : IsUnit j) : a = J := by
  obtain ⟨g,t⟩ := mem_sections.mp l
  rw [totalDegree_mul_of_isDomain u.nz p.ne_zero,unit_degree p,add_zero] at g
  change f.totalDegree ≤ 6 at g
  refine forced_J u.effective.1 (by rw [← u.degree];omega) ?_ (u.adjunction h inj)
  intro i
  have w := ((u.order i).mul (unit_order _ p)).le (t i)
  change 2 ≤ (a.2 i).toNat + 0 at w
  omega

end
end EPI.Incidence.Coble
