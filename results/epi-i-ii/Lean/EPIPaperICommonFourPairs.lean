import EPIPaperICommonBalancedRoot
import Mathlib.NumberTheory.SumFourSquares

/-! All consecutive jet costs through the squared base order using four equal pairs -/

namespace EPI.TenTotals
section
set_option autoImplicit false
open BiranII Finset
variable {d b t S T : ℕ} {q : Fin 10 → ℕ}

section
/-! Independent opposite changes on four disjoint pairs -/
def paired (a b c e f g i j k l : ℕ) : Fin 10 → ℕ :=
  ![a+i,a-i,b+j,b-j,c+k,c-k,e+l,e-l,f,g]

theorem transfer (b i : ℕ) (h : i ≤ b) :
    tri (b+i) + tri (b-i) = tri b + tri b + i^2 := by
  have u := Incidence.Coble.cast_tri (b+i)
  have v := Incidence.Coble.cast_tri (b-i)
  rw [Nat.cast_add] at u
  rw [Nat.cast_sub h] at v
  have y : (tri (b+i):ℤ)+tri (b-i) = tri b+(tri b:ℤ)+(i:ℤ)^2 := by
    linarith only [u,v,Incidence.Coble.cast_tri b]
  exact_mod_cast y

theorem changes {a b c e i j k l : ℕ} (f g : ℕ)
    (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) (hl : l ≤ e) :
    (∑ u,paired a b c e f g i j k l u) = 2*(a+b+c+e)+f+g ∧
    jetLength (paired a b c e f g i j k l) =
      jetLength (paired a b c e f g 0 0 0 0)+(i^2+j^2+k^2+l^2) := by
  simp [paired,Fin.sum_univ_succ,jetLength]
  constructor
  · omega
  linarith only [transfer _ _ hi,transfer _ _ hj,transfer _ _ hk,transfer _ _ hl]
end

section
/-! A balanced list always admits four disjoint equal pairs -/
def level (S k : ℕ) := S/10 + if k ≤ S%10 then 1 else 0

def move (S i j k l : ℕ) : Fin 10 → ℕ :=
  paired (level S 2) (level S 4) (level S 6) (level S 8) (S/10+S%10%2) (S/10) i j k l

theorem level_sum (S : ℕ) :
    2*(level S 2+level S 4+level S 6+level S 8)+(S/10+S%10%2)+S/10 = S := by
  unfold level
  split_ifs <;> omega

theorem move_total {i j k l : ℕ}
    (h : i ≤ S/10) (u : j ≤ S/10) (v : k ≤ S/10) (w : l ≤ S/10) :
    (∑ n, move S i j k l n) = S ∧
    jetLength (move S i j k l) = jetLength (move S 0 0 0 0)+(i^2+j^2+k^2+l^2) := by
  have t := changes (a:=level S 2) (b:=level S 4) (c:=level S 6) (e:=level S 8)
    (S/10+S%10%2) (S/10) (h.trans (Nat.le_add_right _ _))
    (u.trans (Nat.le_add_right _ _)) (v.trans (Nat.le_add_right _ _))
    (w.trans (Nat.le_add_right _ _))
  exact ⟨t.1.trans (level_sum S),t.2⟩

theorem move_cost (S : ℕ) : jetLength (move S 0 0 0 0) = cost S := by
  have h := (move_total (S:=S) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).1
  apply (minimizers h).mpr
  have m (k : ℕ) : level S k = S/10 ∨ level S k = S/10+1 := by unfold level;split <;> omega
  have v : S/10+S%10%2=S/10 ∨ S/10+S%10%2=S/10+1 := by omega
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨m 2,m 2,m 4,m 4,m 6,m 6,m 8,m 8,v,Or.inl rfl⟩
end

section
/-! Every jet excess through the squared base multiplicity is realized -/
theorem realize (S t : ℕ) (h : t ≤ (S/10)^2) :
    ∃ q : Fin 10 → ℕ, ∑ i,q i = S ∧ jetLength q = cost S + t := by
  obtain ⟨i,j,k,l,u⟩ := Nat.sum_four_squares t
  have g (a : ℕ) (p : a^2 ≤ t) : a ≤ S/10 := by
    by_contra! y
    exact (Nat.pow_lt_pow_left y (by decide : (2:ℕ) ≠ 0)).not_ge (p.trans h)
  obtain ⟨v,w⟩ := move_total (g i (by omega)) (g j (by omega)) (g k (by omega)) (g l (by omega))
  rw [u,move_cost] at w
  exact ⟨_,v,w⟩
end

section
/-! A numerical budget sufficient to realize all dimensions down to zero -/
def count (d S : ℕ) := tri (d+1) - cost S

theorem count_le (a : 100 ≤ d) (p : 3*d ≤ S) : count d S ≤ (S/10)^2 := by
  let b := S/10
  have t : 3*d ≤ 10*b+9 := by unfold b;omega
  have f : d*(d+3)+2 ≤ 12*b^2+10*b := by
    have k := Nat.mul_le_mul_right d a
    have g := Nat.pow_le_pow_left (show 3*d-9 ≤ 10*b by omega) 2
    have r : (3*d-9)^2+54*d=9*d^2+81 := by
      have h := congrArg (fun x : ℕ => x^2) (show 3*d-9+9=3*d by omega)
      linarith only [h,show 3*d-9+9=3*d by omega]
    have w : 9*d^2+81 ≤ 100*b^2+54*d := by
      linarith only [r,g]
    linarith only [t,w,a,k]
  have r : tri (d+1) ≤ 10*tri b + b^2 := by
    linarith only [f,tri_double (d+1),tri_double b]
  exact Nat.sub_le_iff_le_add.mpr (by
    unfold cost
    unfold b at r
    omega)

theorem count_iff : 0 < count d S ↔ 0 < index d S := by
  rw [count,index_pos]
  omega

theorem dimension_list (w : count d S ≤ (S/10)^2) (p : t ≤ count d S) :
    ∃ q : Fin 10 → ℕ, ∑ i,q i = S ∧
      jetLength q = cost S + (count d S-t) ∧ tri (d+1)-jetLength q = t := by
  obtain ⟨q,h,y⟩ := realize S (count d S-t) (le_trans (Nat.sub_le _ _) w)
  refine ⟨q,h,y,?_⟩
  unfold count at p y
  omega
end

end
end EPI.TenTotals
