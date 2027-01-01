import EPI.FastCurveNecessary

/-! The original contact permutation consists of two alternating walks from a line contact to a line contact, of lengths sixteen and six measured in labels. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse

def longWalk : Fin 16 → Label := ![0,11,19,8,15,4,5,16,20,9,17,6,7,18,14,3]
def shortWalk : Fin 6 → Label := ![1,12,21,10,13,2]

def pairedStep (i j : Label) : Prop :=
  ∃ k : Fin 11, (i = k.castAdd 11 ∧ j = k.natAdd 11) ∨ (j = k.castAdd 11 ∧ i = k.natAdd 11)

def nodeStep (i j : Label) : Prop :=
  ∃ k : Fin 9, ∃ b : Bool, i = Image.label (k,b) ∧ j = Image.label (k,!b)

def walk {n : ℕ} (p : Fin (n+1) → Label) : Prop :=
  ∀ i : Fin n, if i.val % 2 = 0 then pairedStep (p i.castSucc) (p i.succ)
    else nodeStep (p i.castSucc) (p i.succ)

def visits : Fin 16 ⊕ Fin 6 → Label := Sum.elim longWalk shortWalk

set_option maxHeartbeats 1800000 in
theorem walks : walk longWalk ∧ walk shortWalk ∧ Function.Bijective visits ∧
    longWalk 0 = 0 ∧ longWalk 15 = 3 ∧ shortWalk 0 = 1 ∧ shortWalk 5 = 2 := by
  refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl⟩
  · unfold walk pairedStep nodeStep
    decide +kernel
  · unfold walk pairedStep nodeStep
    decide +kernel
  have b : ∀ i j, visits i = visits j → i = j := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card visits).mpr
    ⟨fun _ _ => b _ _,by decide⟩

variable {B : Type*} {P : Label → B} {n : ℕ}

def ConstantOnEdges (P : Label → B) : Prop :=
  (∀ i : Fin 11, P (i.castAdd 11) = P (i.natAdd 11)) ∧
  (∀ i, P (Image.label (i,false)) = P (Image.label (i,true)))

theorem walk_constant {p : Fin (n+1) → Label} (w : walk p)
    (h : ConstantOnEdges P) (i : Fin (n+1)) : P (p i) = P (p 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    refine Eq.trans ?_ ih
    have v := w i
    split at v
    · obtain ⟨k,⟨d,f⟩|⟨d,f⟩⟩ := v
      · rw [d,f,h.1 k]
      rw [d,f,h.1 k]
    obtain ⟨k,b,d,f⟩ := v
    rw [d,f]
    cases b
    · exact (h.2 k).symm
    exact h.2 k

theorem propagate (h : ConstantOnEdges P) {c : B} (a : P 0 = c) (b : P 1 = c)
    (i : Label) : P i = c := by
  obtain ⟨z,rfl⟩ := walks.2.2.1.surjective i
  cases z with
  | inl k => exact (walk_constant walks.1 h k).trans a
  | inr k => exact (walk_constant walks.2.1 h k).trans b

end
end EPI.Incidence.Coble.FastCurve
