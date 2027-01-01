import EPI.SexticFull

/-! The actual character submatrices, keeping *all* columns in
the specified residue class, including nonpivot columns. -/
namespace EPI.Sextic.Sample
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
variable {H Q U L k n : ℕ}

abbrev Monomials (H Q k : ℕ) := {b : Col H Q // weight b % 5 = k}

def character (H Q U L k : ℕ) : Matrix (Row U L) (Monomials H Q k) F :=
  (base H Q U L).submatrix _root_.id Subtype.val

theorem rank_character (h : Block H Q U L k n) (e : (tests U L).length = n) :
    (character H Q U L k).rank = n := by
  obtain ⟨c,hc,hr⟩ := h
  let s : Fin n → Monomials H Q k := fun i => ⟨c i,hc i⟩
  apply le_antisymm
  · exact (Matrix.rank_le_card_height _).trans_eq ((Fintype.card_fin _).trans e)
  · exact hr.trans ((character H Q U L k).rank_submatrix_le _root_.id s)

theorem kernel_character (h : Block H Q U L k n) (e : (tests U L).length = n) :
    finrank F (ker (character H Q U L k).mulVecLin) = Fintype.card (Monomials H Q k) - n := by
  have he := (character H Q U L k).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,rank_character h e,finrank_pi] at he
  omega

theorem rectangle_count (h : ∀ j : Fin 5, Block H Q U L j.val n)
    (e : (tests U L).length = n) (hd : H+2*Q ≤ 20*U) :
    (allRows H Q U L).rank = 5*n ∧
    finrank F (ker (allRows H Q U L).mulVecLin) = (H+1)*(Q+1) - 5*n := by
  have a : (allRows H Q U L).rank = 5*n := by
    rw [rank_eq _ _ _ _ hd]
    apply le_antisymm
    · apply (Matrix.rank_le_card_height _).trans_eq
      simp [Row,e]
    · simpa using bound (fun _ => n) h
  refine ⟨a,?_⟩
  have b := (allRows H Q U L).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,a,finrank_pi,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at b
  omega

end
end EPI.Sextic.Sample
