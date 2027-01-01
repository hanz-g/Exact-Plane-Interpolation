import EPI.CollisionRankChanges

/-! Part II §9. A direct integer proof of the two-sided count lemma.
When a capacity is forced by a tight cut, no tight cut can charge it twice.
We do not require monotonicity in the induction. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

variable {i : I} {c : I → ℕ} {f g : Finset I → ℕ} {a : ℕ}

def mark (i : I) (X : Finset I) : ℕ := if i ∈ X then 1 else 0
def useOne (c : I → ℕ) (i : I) (j : I) := c j - if j = i then 1 else 0
def release (x : I → ℕ) (i : I) (j : I) := x j + if j = i then 1 else 0
def debit (f : Finset I → ℕ) (i : I) (X : Finset I) := f X - mark i X

theorem mark_sum (x : I → ℕ) (i : I) (X : Finset I) :
    ∑ j ∈ X, release x i j = ∑ j ∈ X, x j + mark i X := by
  simp [release,mark,sum_add_distrib]

theorem used (hc : 0 < c i) (X : Finset I) :
    ∑ j ∈ X, useOne c i j + mark i X = ∑ j ∈ X, c j := by
  rw [← mark_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold release useOne
  split <;> first | omega | subst j;omega

theorem release_le (hc : 0 < c i) {x : I → ℕ} (hx : x ≤ useOne c i) :
    release x i ≤ c := by
  intro j
  have hj := hx j
  unfold release
  unfold useOne at hj
  by_cases e : j = i
  · subst j;simp at hj ⊢;omega
  simp [e] at hj ⊢
  exact hj

def Submod (f : Finset I → ℕ) : Prop :=
  ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

theorem debited (h : ∀ X, i ∈ X → 0 < f X) (X : Finset I) :
    debit f i X + mark i X = f X := by
  unfold debit mark
  split
  · have := h X ‹_›;omega
  omega

theorem Submod.debit_one (hf : Submod f) (h : ∀ X, i ∈ X → 0 < f X) :
    Submod (debit f i) := by
  intro X Y
  have l := hf X Y
  have u : mark i (X ∩ Y) + mark i (X ∪ Y) = mark i X + mark i Y := by
    by_cases x : i ∈ X <;> by_cases y : i ∈ Y <;> simp [mark,x,y]
  have := debited h X
  have := debited h Y
  have := debited h (X ∩ Y)
  have := debited h (X ∪ Y)
  omega

variable [Fintype I]

def spare (c : I → ℕ) (X Y : Finset I) :=
  ∑ i ∈ univ \ (X ∪ Y), c i

def cost (f g : Finset I → ℕ) (c : I → ℕ) (X Y : Finset I) :=
  f X + g Y + spare c X Y

def Covers (f g : Finset I → ℕ) (c : I → ℕ) (a : ℕ) : Prop :=
  ∀ X Y, a ≤ cost f g c X Y

theorem used_outside (hc : 0 < c i) (X Y : Finset I) :
    spare (useOne c i) X Y + mark i (univ \ (X ∪ Y)) = spare c X Y :=
  used hc _


theorem spare_as_sum (c : I → ℕ) (X Y : Finset I) :
    spare c X Y = ∑ i, if i ∈ X ∪ Y then 0 else c i := by
  have e : univ \ (X ∪ Y) = univ.filter (fun i => i ∉ X ∪ Y) := by ext;simp
  simp only [spare,e,sum_filter,ite_not]

theorem spare_comm (c : I → ℕ) (X Y : Finset I) : spare c X Y = spare c Y X := by
  rw [spare,spare,union_comm]

theorem spare_cross {X Y A B : Finset I} (hc : 0 < c i)
    (u : i ∉ X) (v : i ∉ Y) (x : i ∈ A) (y : i ∈ B) :
    spare c (X ∩ A) (Y ∪ B) + spare c (X ∪ A) (Y ∩ B) <
      spare c X Y + spare c A B := by
  simp only [spare_as_sum,← sum_add_distrib]
  refine sum_lt_sum ?_ ⟨i,mem_univ _,?_⟩
  · intro j _
    by_cases a : j ∈ X <;> by_cases b : j ∈ Y <;>
      by_cases h : j ∈ A <;> by_cases k : j ∈ B <;> simp [a,b,h,k]
  simp [u,v,x,y,hc]

theorem spare_shrink {X Y A : Finset I} (hc : 0 < c i)
    (u : i ∉ X) (v : i ∉ Y) (x : i ∈ A) :
    spare c (X ∪ A) Y < spare c X Y := by
  simp only [spare_as_sum]
  refine sum_lt_sum ?_ ⟨i,mem_univ _,?_⟩
  · intro j _
    by_cases a : j ∈ X <;> by_cases b : j ∈ Y <;>
      by_cases h : j ∈ A <;> simp [a,b,h]
  simp [u,v,x,hc]

theorem Covers.swap (h : Covers f g c a) : Covers g f c a := by
  intro X Y
  rw [cost,add_comm (g X),spare_comm]
  exact h Y X

theorem Covers.forced {X Y : Finset I} (h : Covers f g c a) (hc : 0 < c i)
    (l : cost f g (useOne c i) X Y < a) :
    cost f g c X Y = a ∧ i ∉ X ∧ i ∉ Y := by
  have k := h X Y
  have s := used_outside hc X Y
  unfold cost at *
  by_cases t : i ∈ X ∪ Y
  · simp [mark,t] at s;omega
  simp [mark,t] at s
  have e := not_or.mp (mem_union.not.mp t)
  exact ⟨by omega,e⟩

end
end EPI.Matching
