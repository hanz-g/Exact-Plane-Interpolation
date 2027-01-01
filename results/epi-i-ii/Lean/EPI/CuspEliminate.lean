import EPI.CuspMatrix

/-! Exact determinant formula for a division-free pivot. All row operations are performed over the original coefficient ring. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
variable {R : Type*} [CommRing R] {n : ℕ}

def elim (M : Matrix (Fin (n+1)) (Fin (n+1)) R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i j => if i=0 then (if j=0 then 1 else 0) else
    if j=0 then -M i 0 else if i=j then M 0 0 else 0

theorem elim_det (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (elim M).det = (M 0 0)^n := by
  have t : (elim M).submatrix Fin.succ Fin.succ =
      diagonal (fun _ : Fin n => M 0 0) := by
    ext i j : 1
    simp [elim,diagonal_apply]
  rw [det_succ_row_zero,Fin.sum_univ_succ,show (0 : Fin (n+1)).succAbove = Fin.succ from funext fun i => Fin.zero_succAbove i,t,det_diagonal]
  simp [elim]

theorem elim_top (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (j : Fin (n+1)) :
    (elim M * M) 0 j = M 0 j := by
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [elim]

theorem elim_rest (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin n) (j : Fin (n+1)) :
    (elim M * M) i.succ j = M 0 0 * M i.succ j - M i.succ 0 * M 0 j := by
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [elim,ite_mul,sub_eq_add_neg,add_comm]

theorem step_det (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (M 0 0)^n * M.det = M 0 0 * (step M).det := by
  have t : (elim M * M).submatrix Fin.succ Fin.succ = step M :=
    Matrix.ext fun i j => elim_rest M i j.succ
  rw [← elim_det M,← det_mul,det_succ_column_zero,Fin.sum_univ_succ,
    show (0 : Fin (n+1)).succAbove = Fin.succ from funext fun i => Fin.zero_succAbove i,t,elim_top]
  simp [elim_rest,mul_comm]

end
end EPI.Incidence.Coble.Cusp
