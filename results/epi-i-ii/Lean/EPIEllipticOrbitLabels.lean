import EPIEllipticFoldDomain
import EPIEllipticPolynomialRows

/-! The half-open windows are disjoint. Their parity labels agree with the indices of the limiting matrix. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

theorem Fold.rigid (a : d ≤ n) (y : e ≤ n) (f : Fold n d e) : e = d := by
  have := f.gap a
  omega

theorem Fundamental.unique (g : Fundamental n N l v d) (w : Fundamental n N l u e)
    (b : Balanced n h l) (o : Orbit n h v d u e) : u = v ∧ e = d := by
  obtain ⟨y,_,a,c⟩ := w
  obtain ⟨z,_,r,s⟩ := g
  have q := b.lt z
  rcases o with ⟨t,f⟩|⟨t,f⟩
  · obtain rfl := f.rigid z y
    have := t.trichotomy b.height.le
    omega
  · rw [← Nat.cast_sub z] at f
    have := f.rigid (Nat.sub_le _ _) y
    subst e
    have := b.comp d z
    have := t.odd b.height.le
    omega

open scoped Classical
variable {i : Fin (n+1)} {k : Fin (len l i)}

def freq (N : ℤ) (l : ℕ → ℤ) (i : Fin (n+1)) (k : Fin (len l i)) : ℤ :=
  if Tied N l i then 2*(k.val+1:ℤ)-l i else 2*k.val+1-l i

theorem label_props (b : Balanced n h l) (N : ℤ) (i : Fin (n+1)) (k : Fin (len l i)) :
    Fundamental n N l (freq N l i k) i.val := by
  have a : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have t := b.positive i a
  have y : k.val < (l i).toNat := k.isLt
  refine ⟨a,?_,?_,?_⟩
  · unfold freq
    split <;> rename_i g <;> unfold Tied weight at g <;>
      rw [Int.even_iff] at g ⊢ <;> omega
  · unfold freq; split <;> omega
  · unfold freq; split <;> omega

theorem label_end (N : ℤ) (l : ℕ → ℤ) (i : Fin (n+1)) (k : Fin (len l i)) :
    freq N l i k = l i ↔ Tied N l i ∧ k.val+1 = len l i := by
  have t : k.val < (l i).toNat := k.isLt
  by_cases h : Tied N l i <;> simp [freq,h,len] <;> omega

theorem label_onto (g : Fundamental n N l v i.val) : ∃ k : Fin (len l i), freq N l i k = v := by
  obtain ⟨_,p,r,s⟩ := g
  rw [Int.even_iff] at p
  by_cases a : Tied N l i
  · simp only [freq,ite_eq_left a]
    unfold Tied weight at a
    rw [Int.even_iff] at a
    exact ⟨⟨((v+l i)/2-1).toNat,by unfold len; omega⟩,by simp only; omega⟩
  · simp only [freq,ite_eq_right a]
    unfold Tied weight at a
    rw [Int.even_iff] at a
    exact ⟨⟨((v+l i-1)/2).toNat,by unfold len; omega⟩,by simp only; omega⟩

end
end EPI.Elliptic
