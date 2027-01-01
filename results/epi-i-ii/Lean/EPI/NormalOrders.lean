import EPI.CuspPencil

/-! Independent branch orders on the marked normalization. A sum exceeding the degree forces the entire binary restriction to vanish. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

def ell (x : Point K) (i : Branch) := vanishAt (branch x i)

theorem ell_prime (x : Point K) (i : Branch) : Prime (ell x i) :=
  branch_prime (branch_ne x i)

theorem other_ne (o : Marked.Open x) {i j : Branch} (u : i ≠ j) :
    eval (branch x i) (ell x j) ≠ 0 := by
  rw [ell,vanishing]
  exact (branch_sep o).distinct _ _ u

theorem joint_orders (o : Marked.Open x) {P : H 2 K} {k : Branch → ℕ}
    (a : ∀ i, ell x i ^ k i ∣ P) (s : Finset Branch) :
    (∏ i ∈ s, ell x i ^ k i) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    obtain ⟨q,l⟩ := ih
    have r : ¬ ell x i ∣ ∏ j ∈ s, ell x j ^ k j := by
      intro d
      have y := map_dvd (eval (branch x i)) d
      rw [ell,vanish_self,zero_dvd_iff,map_prod] at y
      apply absurd y
      apply prod_ne_zero_iff.mpr
      intro j t
      rw [map_pow]
      exact pow_ne_zero _ (other_ne o (show i ≠ j from fun e => h (by rwa [e])))
    rw [prod_insert h,mul_comm,l]
    exact mul_dvd_mul_left _ ((ell_prime x i).pow_dvd_of_dvd_mul_left _
      r (l ▸ a i))

theorem exhausted_orders (o : Marked.Open x) {P : H 2 K} {k : Branch → ℕ}
    (h : P.IsHomogeneous n) (l : n < ∑ i, k i) (a : ∀ i, ell x i ^ k i ∣ P) :
    P = 0 := by
  by_contra b
  obtain ⟨q,y⟩ := joint_orders o a univ
  have z : (∏ i, ell x i ^ k i).IsHomogeneous (∑ i, k i) := by
    exact IsHomogeneous.prod _ _ _ fun i _ => by
      simpa only [one_mul,ell] using (linear_vanish (branch x i)).pow (k i)
  have t := h.totalDegree b
  rw [y] at b t
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul b) (right_ne_zero_of_mul b),
    z.totalDegree (left_ne_zero_of_mul b)] at t
  omega

end
end EPI.Incidence.Coble.Normal
