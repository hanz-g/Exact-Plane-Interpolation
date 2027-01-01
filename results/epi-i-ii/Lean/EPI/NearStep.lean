import EPI.NearRow

/-! One step of the length calculation, including the overfull row.
If the three direction weights exceed the row dimension, the ideal is unchanged. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)
variable (p : K × K) (w : Orders)

theorem remove_row :
    colength (node o p w) + finrank K (range (first o p w)) = colength (node o p w.up) := by
  let U := (node o p w).restrictScalars K
  let F := (proj (node o p w.up)).toLinearMap.domRestrict U
  have t : ker (first o p w) = ker F := by
    ext v
    rw [mem_ker,mem_ker]
    change top w.l (shift p v.val) = 0 ↔ proj (node o p w.up) v.val = 0
    rw [proj_zero,up_iff,and_iff_right (show v.val ∈ node o p w from v.property)]
  have a := (first o p w).quotKerEquivRange.finrank_eq
  rw [t,F.quotKerEquivRange.finrank_eq] at a
  have q := quotient_dim (node o p w.up) (node o p w)
  rw [sup_eq_right.mpr (up_le ..)] at q
  rw [← a]
  unfold F
  rw [range_domRestrict]
  exact q

theorem length_step :
    colength (node o p w) + (w.l+1-near w) = colength (node o p w.up) := by
  rcases le_or_gt (near w) w.l with h|h
  · have a := remove_row o p w
    rw [row_bounded o p w h,multiple_rank (divisor_ne o w 0),forms_rank] at a
    rw [show w.l+1-near w = w.l-near w+1 by omega]
    exact a
  rw [Nat.sub_eq_zero_of_le h,add_zero,forced o p w h]

theorem charges_step (w : Orders) :
    charges w + (w.l+1) = charges w.up + near w := by
  simp only [charges,near,Orders.up,tri_step]
  have a := tri_drop w.p
  have b := tri_drop w.q
  have c := tri_drop w.r
  omega

end
end EPI.Adjoint.Near
