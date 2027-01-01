import EPI.TailPowers

/-! Two consecutive integers in the half-open interval give one choice below 200000 and a separated pair above it. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {d m a b s k : ℤ} {c : ℝ}

def width (s k : ℤ) : ℝ := k + 1/2 - 12*(s:ℝ)/19

def Inside (c : ℝ) (s : ℤ) : Prop := 3.54 ≤ (s:ℝ)-c ∧ (s:ℝ)-c < 5.54

theorem adjacent (c : ℝ) : ∃ s, Inside c s ∧ Inside c (s+1) := by
  refine ⟨⌈c+3.54⌉,?_⟩
  have a := Int.le_ceil (c+3.54)
  have h := Int.ceil_lt_add_one (c+3.54)
  unfold Inside
  push_cast
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

def bound (m : ℤ) : ℝ := if m < 200000 then 19 else 32

structure Select (d m a b : ℤ) (c : ℝ) : Prop where
  even : 2 ∣ a
  inside : Inside c (EPI.Tail.s d m a b)
  ok : good (EPI.Tail.s d m a b) (κ d m a b)
  band : -19 ≤ width (EPI.Tail.s d m a b) (κ d m a b) ∧
    width (EPI.Tail.s d m a b) (κ d m a b) < bound m

theorem make (e : Powers d m s k a b) (g : Inside c s)
    (t : good s k) (f : -722 ≤ offset s k)
    (j : offset s k < if m < 200000 then 722 else 1216) : Select d m a b c := by
  obtain ⟨u,v⟩ := e.recover
  refine ⟨e.even,u.symm ▸ g,by rwa [u,v],?_⟩
  rw [u,v]
  have z : 38*width s k = (offset s k:ℝ) := by
    unfold width offset
    push_cast
    ring
  have l : (-722:ℝ) ≤ offset s k := by exact_mod_cast f
  unfold bound
  split_ifs at j ⊢
  · have b : (offset s k:ℝ) < 722 := by exact_mod_cast j
    constructor <;> linarith
  · have b : (offset s k:ℝ) < 1216 := by exact_mod_cast j
    constructor <;> linarith

theorem short_one (d : ℤ) (t : m < 200000) (h : Inside c s) (u : good s (rounds d m s)) :
    ∃ a b, Select d m a b c := by
  obtain ⟨e,f,g⟩ := rounds_ok d m s
  obtain ⟨a,b,j⟩ := powers_of_congruence g
  exact ⟨a,b,make j h u e (by rwa [ite_eq_left t])⟩

theorem short_choice (d : ℤ) (t : m < 200000) (c : ℝ) :
    ∃ a b, Select d m a b c := by
  obtain ⟨s,u,v⟩ := adjacent c
  rcases either d m s with h|h
  · exact short_one d t u h
  · exact short_one d t v h

theorem separated {a' b' k' : ℤ} (x : Powers d m s k a b) (y : Powers d m (s+1) k' a' b')
    (g : k'-k = -25 ∨ k'-k = 13 ∨ k'-k = 51) :
    b'-b = -19 ∨ b'-b = 9 ∨ b'-b = 37 := by
  obtain ⟨i,_,j⟩ := x
  obtain ⟨u,_,v⟩ := y
  omega

theorem long_choice (d : ℤ) (t : 200000 ≤ m) (c : ℝ) :
    ∃ a b a' b', Select d m a b c ∧ Select d m a' b' c ∧
      (b'-b = -19 ∨ b'-b = 9 ∨ b'-b = 37) := by
  obtain ⟨s,u,v⟩ := adjacent c
  obtain ⟨g,h,i,j⟩ := fix d m s
  obtain ⟨g',h',i',j'⟩ := fix d m (s+1)
  obtain ⟨a,b,x⟩ := powers_of_congruence j
  obtain ⟨a',b',y⟩ := powers_of_congruence j'
  refine ⟨a,b,a',b',make x u g h ?_,make y v g' h' ?_,separated x y (gap d m s)⟩
  · rwa [ite_eq_right (not_lt.mpr t)]
  · rwa [ite_eq_right (not_lt.mpr t)]

end
end EPI.Tail
