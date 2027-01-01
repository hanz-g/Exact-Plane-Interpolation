import EPI.PeriodSequence

/-! Induction across every term and both endpoints of every joined block. The initial exponent is excluded, the terminal exponent is included. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
namespace Residue

def Both (j : ℕ) := cap < ((center:R)+term j).val ∧ cap < ((center:R)-term j).val

variable {j n x y u v : ℕ}

theorem State.both (h : State j x y) (e : ok y = true) : Both (j+1) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  have p : (center:R)-(y:R) = ((center+modulus-y:ℕ):R) := by
    rw [Nat.cast_sub (by have := h.2.1; omega),Nat.cast_add,ZMod.natCast_self,add_zero]
  rw [Both,← h.2.2.2,p,← Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast]
  exact ⟨of_decide_eq_true a,of_decide_eq_true b⟩

def Checked (j n u v : ℕ) :=
  State (j+n) u v ∧ ∀ i, j < i → i ≤ j+n → Both i

theorem sweep_correct (e : sweep n x y u v = true) (h : State j x y) :
    Checked j n u v := by
  induction n generalizing j x y with
  | zero =>
    simp only [sweep,Bool.and_eq_true_iff,beq_iff_eq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨h,fun i _ _ => by omega⟩
  | succ n ih =>
    rw [sweep,Bool.and_eq_true_iff] at e
    obtain ⟨z,t⟩ := ih e.2 h.next
    rw [show j+1+n = j+n.succ by omega] at z
    refine ⟨z,fun i a b => ?_⟩
    rcases eq_or_ne i (j+1) with rfl|w
    · exact h.both e.1
    exact t i (by omega) (by omega)

theorem Chain.correct (e : Chain n x y u v) (h : State j x y) :
    Checked j n u v := by
  induction e generalizing j with
  | block p => exact sweep_correct p h
  | @join n m a b c d f g _ _ left right =>
    obtain ⟨t,u⟩ := left h
    obtain ⟨z,v⟩ := right t
    rw [Nat.add_assoc] at z
    refine ⟨z,fun i p l => ?_⟩
    rcases le_or_gt i (j+n) with q|q
    · exact u i p q
    exact v i q (by omega)

end Residue

end
end EPI.Period
