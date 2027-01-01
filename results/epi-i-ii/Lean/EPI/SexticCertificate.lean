import EPI.SexticColumn

/-! A packed right inverse for each character block. The input words
are checked columns of the smaller representative matrix. -/
namespace EPI.Sextic.Sample
open EPI.Packed EPI.Hasse PaperOnePacked
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

theorem checked {H Q U L k n : ℕ} (cfg : Layout) (ws : List ℕ)
    (hl : cfg.limit < 2^cfg.width) (hh : 1021*cfg.limit+1 < 2^cfg.width)
    (small : ws.length * ((2^cfg.scalar-1)*1020) < 2^cfg.width)
    (ht : (tests U L).length = n) (hn : ws.length = n)
    (hm : Matches (good H Q U L (2^cfg.width) k) ws)
    (hc : Covered (audit cfg 1021 n ws) 0 n) :
    Block H Q U L k n := by
  subst n
  have col (a : Fin ws.length) :
      ∃ (c₀ : Col H Q) (f : Row U L → ℕ),
        weight c₀ % 5 = k ∧ ws.get a = encode (2^cfg.width) f ∧
        (∀ j, f j ≤ 1020) ∧ ∀ j, (f j : F) = base H Q U L j c₀ := by
    obtain ⟨⟨i,j⟩,h⟩ := hm (ws.get a) (List.get_mem _ a)
    simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    refine ⟨(⟨i,Nat.lt_succ_of_le h.1.1⟩,⟨j,Nat.lt_succ_of_le h.1.2.1⟩),
      raw H U i j ∘ (tests U L).get,h.1.2.2,?_,fun b => raw_small _ _ _ _ _,
      fun b => raw_cast H U i j h.1.1 _⟩
    rw [h.2,column,← word_ofFn,← List.map_ofFn,List.ofFn_get]
  choose cs f weightOk hf smallF he using col
  have hw : ws = List.ofFn fun i => encode (2^cfg.width) (f i) :=
    (List.ofFn_get ws).symm.trans (congrArg List.ofFn (funext hf))
  have g := le_rank cfg small hl hh (base H Q U L |>.submatrix id cs).transpose
    f smallF he ws hw hc
  rw [Matrix.rank_transpose] at g
  unfold Block Orbit.Block
  rw [← hn]
  exact ⟨cs,weightOk,hn.le.trans g⟩

end EPI.Sextic.Sample
