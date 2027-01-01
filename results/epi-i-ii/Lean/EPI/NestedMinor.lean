import EPI.NestedMatrix

/-! A single larger independent list certifies any prefix contained
in the smaller rectangle. No equality of maximal ranks is presumed. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
variable {H Q L w z k n : ℕ} {u : ℤ} {ts : List Tag}

def Independent (H : ℕ) (u : ℤ) (L z : ℕ) (ts : List Tag) :=
  Function.Injective (sub H u L z ts.get).mulVec

theorem Independent.restrict (h : Independent H u L z ts)
    (hn : n ≤ ts.length) :
    Function.Injective (sub H u L z (ts.get ∘ Fin.castLE hn)).mulVec := by
  rw [Independent,mulVec_injective_iff] at h
  rw [mulVec_injective_iff]
  exact h.comp _ (Fin.castLE_injective hn)

def eligible (H Q k δ : ℕ) (a : Tag) : Bool :=
  decide (a.1 ≤ H ∧ δ ≤ a.2 ∧ a.2-δ ≤ Q ∧ (a.1+2*(a.2-δ))%5 = k)

theorem Independent.earlier (h : Independent H u L z ts)
    (hz : w ≤ z) (hn : n ≤ ts.length)
    (ok : (ts.take n).all (eligible H Q k (z-w)) = true) :
    Minor H Q u L w k n := by
  let a := ts.get ∘ Fin.castLE hn
  have f (j : Fin n) :
      (a j).1 ≤ H ∧ z-w ≤ (a j).2 ∧ (a j).2-(z-w) ≤ Q ∧
        ((a j).1+2*((a j).2-(z-w)))%5 = k := by
    have hj : a j ∈ ts.take n := List.mem_take_iff_getElem.mpr
      ⟨j.val, lt_min j.isLt (lt_of_lt_of_le j.isLt hn),rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp ok _ hj)
  let b : Fin n → Tag := fun i => ((a i).1,(a i).2-(z-w))
  let cs : Fin n → Col H Q := fun i =>
    (⟨(b i).1,Nat.lt_succ_of_le (f i).1⟩,⟨(b i).2,Nat.lt_succ_of_le (f i).2.2.1⟩)
  have shift : shiftTag (z-w) ∘ b = a := by
    funext i
    exact Prod.ext rfl (Nat.sub_add_cancel (f i).2.1)
  have inj : Function.Injective (sub H u L w b).mulVecLin := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro v e
    have g := kernel_shift (z-w) (show sub H u L w b *ᵥ v = 0 from e)
    rw [shift,Nat.add_sub_of_le hz] at g
    apply h.restrict hn
    exact g.trans (mulVec_zero _).symm
  refine ⟨cs,fun i => (f i).2.2.2,?_⟩
  have r := finrank_range_of_inj inj
  rw [finrank_range_mulVecLin,finrank_pi,Fintype.card_fin] at r
  exact r.ge

end
end EPI.Roster.Five
