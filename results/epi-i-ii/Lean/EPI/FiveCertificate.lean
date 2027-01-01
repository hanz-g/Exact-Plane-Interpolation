import EPI.FivePacked

/-! Certification of a chosen minor by a packed inverse. The five
characters need neither the same minor nor the same rank. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPI.Packed EPI.Hasse PaperOnePacked

theorem certify {H Q l w k n : ℕ} {u : ℤ} (cfg : Layout) (rs ws : List ℕ)
    (hl : cfg.limit < 2^cfg.width) (hh : 1021*cfg.limit+1 < 2^cfg.width)
    (small : ws.length * ((2^cfg.scalar-1)*1020) < 2^cfg.width)
    (ht : rs.length = n) (hn : ws.length = n)
    (hm : Matches (valid H Q u w (2^cfg.width) k (chosen u l rs)) ws)
    (hc : Covered (audit cfg 1021 n ws) 0 n) :
    Minor H Q u l w k n := by
  subst n
  have col (a : Fin ws.length) :
      ∃ (c₀ : Col H Q) (f : Fin rs.length → ℕ),
        weight c₀ % 5 = k ∧ ws.get a = encode (2^cfg.width) f ∧
        (∀ j, f j ≤ 1020) ∧ ∀ j, (f j : F) = seed H Q u l w (select u l (rs.get j)) c₀ := by
    obtain ⟨⟨i,j⟩,h⟩ := hm (ws.get a) (List.get_mem _ a)
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    refine ⟨(⟨i,Nat.lt_succ_of_le h.1.1⟩,⟨j,Nat.lt_succ_of_le h.1.2.1⟩),
      (cell H u w i j ∘ (fun r => testAt (u := u) (select u l r))) ∘ rs.get,
      h.1.2.2,h.2.trans (packed_eq ..),fun _ => cell_small _ _ _ _ _ _,
      fun _ => cell_cast H u w i j h.1.1 _⟩
  choose cs f weightOk hf smallF he using col
  have hw : ws = List.ofFn fun i => encode (2^cfg.width) (f i) :=
    (List.ofFn_get ws).symm.trans (congrArg List.ofFn (funext hf))
  have g := le_rank cfg small hl hh ((seed H Q u l w).submatrix
    (select u l ∘ rs.get) cs).transpose f smallF he ws hw hc
  rw [rank_transpose] at g
  rw [← hn]
  exact minor_of_sub cs weightOk (hn.le.trans g)

theorem empty {H Q l w k : ℕ} {u : ℤ} : Minor H Q u l w k 0 :=
  ⟨Fin.elim0,fun j => Fin.elim0 j, Nat.zero_le _⟩

end
end EPI.Roster.Five
