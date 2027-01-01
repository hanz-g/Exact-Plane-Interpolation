import EPI.CobleMinors

/-! Each raw square matrix is a submatrix of the actual marked jet map. A nonzero determinant excludes all sections in the tested degree. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

open EPIShared.ActualAtSitesMatrix BiranII

variable {K : Type*} [Field K] {m : ℕ}

def column {d : ℕ} (a : ℕ × ℕ) (h : a.1+a.2 < d) : Column d :=
  ⟨⟨a.1+a.2,h⟩,⟨a.1,by dsimp;omega⟩⟩

theorem rev_col {d : ℕ} (a : ℕ × ℕ) (h : a.1+a.2 < d) :
    (column a h).2.rev.val = a.2 := by
  simp [column,Fin.val_rev]

theorem indices (a : fits m) (i : Fin (dim m)) :
    (rlabel m i.val).2.1 + (rlabel m i.val).2.2 < orders m (rlabel m i.val).1 ∧
    (clabel m i.val).1 + (clabel m i.val).2 < deg m+1 := by
  have t := test_ok a i.val i.isLt
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  exact t

def rowIndex (a : fits m) (i : Fin (dim m)) : Row (orders m) :=
  ⟨(rlabel m i.val).1,column _ (indices a i).1⟩

def colIndex (a : fits m) (i : Fin (dim m)) : Column (deg m+1) :=
  column _ (indices a i).2

theorem honest (a : fits m) (v : Ten → K × K) :
    ((universalMatrix ℤ (orders m) (deg m+1)).map (specialize v)).submatrix
      (rowIndex a) (colIndex a) = square v m := by
  rw [specialize_matrix]
  ext i j : 1
  rw [Matrix.submatrix_apply,universalMatrix_eval_entry]
  simp only [deltaJet,digit,colIndex,rowIndex,rev_col]
  rfl

theorem full (a : fits m) {v : Ten → K × K} (b : (square v m).det ≠ 0) :
    planeDim (orders m) v (deg m+1) = 0 := by
  have e := rank_add_planeDim (orders m) v (deg m+1)
  have t := Matrix.rank_submatrix_le ((universalMatrix ℤ (orders m) (deg m+1)).map
    (specialize v)) (rowIndex a) (colIndex a)
  rw [honest a,Matrix.rank_of_isUnit _ ((square v m).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr b)),Fintype.card_fin,dim] at t
  omega

end
end EPI.Incidence.Coble
