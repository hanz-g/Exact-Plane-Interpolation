import EPI.MatchCosts

/-! Lowering a forced capacity and both associated rank bounds.
Crossing two tight pairs gives a strict inequality in the unused capacity. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

variable [Fintype I] {i : I} {c : I → ℕ} {f g : Finset I → ℕ} {a : ℕ}
    {X Y : Finset I}

theorem Covers.positive (h : Covers f g c a) (hf : Submod f) (hc : 0 < c i)
    (l : cost f g c X Y = a) (u : i ∉ X) (v : i ∉ Y) :
    ∀ A, i ∈ A → 0 < f A := by
  intro A x
  have b := spare_shrink hc u v x
  have e := h (X ∪ A) Y
  have r := hf X A
  unfold cost at l e
  omega

theorem Covers.strict_cross (h : Covers f g c a) (hf : Submod f) (hg : Submod g)
    (hc : 0 < c i) (l : cost f g c X Y = a) (u : i ∉ X) (v : i ∉ Y)
    {A B : Finset I} (x : i ∈ A) (y : i ∈ B) : a < cost f g c A B := by
  have e := spare_cross hc u v x y
  have m := h (X ∩ A) (Y ∪ B)
  have n := h (X ∪ A) (Y ∩ B)
  have r := hf X A
  have s := hg Y B
  unfold cost at l m n ⊢
  omega

theorem Covers.decrement (h : Covers f g c (a+1)) (hf : Submod f) (hg : Submod g)
    (hc : 0 < c i) (l : cost f g c X Y = a+1) (u : i ∉ X) (v : i ∉ Y) :
    Submod (debit f i) ∧ Submod (debit g i) ∧
      Covers (debit f i) (debit g i) (useOne c i) a := by
  have l' : cost g f c Y X = a+1 := by rw [cost,add_comm (g Y),spare_comm];exact l
  have pf := h.positive hf hc l u v
  have pg := h.swap.positive hg hc l' v u
  refine ⟨hf.debit_one pf,hg.debit_one pg,?_⟩
  intro A B
  have s := used_outside hc A B
  have df := debited pf A
  have dg := debited pg B
  have t := h A B
  have r : i ∈ A → i ∈ B → a+1 < cost f g c A B := h.strict_cross hf hg hc l u v
  unfold cost at t r ⊢
  by_cases x : i ∈ A <;> by_cases y : i ∈ B <;>
    simp [mark,x,y] at s df dg r <;> omega

end
end EPI.Matching
