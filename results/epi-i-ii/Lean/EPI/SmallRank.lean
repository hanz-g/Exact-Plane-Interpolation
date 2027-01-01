import EPI.SexticSample

/-! Small rank certificates on a specified leading square. -/
namespace EPI.Sextic.Sample
open Matrix
set_option autoImplicit false

local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

variable {m n t : ℕ}

theorem lower (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin t) (Fin t) F)
    (hm : t ≤ m) (hn : t ≤ n)
    (e : ∀ i j, (B * A.submatrix (Fin.castLE hm) (Fin.castLE hn)) i j =
      if i = j then 1 else 0) : t ≤ A.rank := by
  let V := A.submatrix (Fin.castLE hm) (Fin.castLE hn)
  have he : B * V = 1 := Matrix.ext fun i j => (e i j).trans Matrix.one_apply.symm
  have h := Matrix.rank_mul_le_right B V
  rw [he,Matrix.rank_one,Fintype.card_fin] at h
  exact h.trans (A.rank_submatrix_le _ _)

theorem upper (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin t) (Fin n) F)
    (hn : t ≤ n) (e : ∀ i j, ((A.submatrix id (Fin.castLE hn) * B) i j == A i j) = true) :
    A.rank ≤ t := by
  have he : A.submatrix id (Fin.castLE hn) * B = A := Matrix.ext fun i j => beq_iff_eq.mp (e i j)
  have a := Matrix.rank_mul_le_left (A.submatrix id (Fin.castLE hn)) B
  rw [he] at a
  exact a.trans ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _))

theorem full (A : Matrix (Fin m) (Fin n) F) (h : min m n ≤ A.rank) : A.rank = min m n :=
  le_antisymm (le_min
    (A.rank_le_card_height.trans_eq (Fintype.card_fin _))
    (A.rank_le_card_width.trans_eq (Fintype.card_fin _))) h

end EPI.Sextic.Sample
