import EPI.PeriodSeparation
import EPI.TailElliptic

/-! The arithmetic alternative of Proposition 10.1. The single test allows either sign of J. For the pair use exactly the four positive exponents of the two neighboring choices. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
open EPI.Tail

variable {K S : Type*} [Field K] [CommRing S] {w : K} {d m b b' : ℤ}

def Bad (w : K) (d m n : ℤ) :=
  Exceptional w n.toNat (linearJ d m n).natAbs

def Clean (w : K) (d m b : ℤ) := ∀ n : ℤ, n = b-1 ∨ n = b → ¬ Bad w d m n

def ShortRange (d m b : ℤ) := ∀ n : ℤ, n = b-1 ∨ n = b →
  3 ≤ |linearJ d m n| ∧ |linearJ d m n| ≤ 1000000 ∧ n ≤ 10*|linearJ d m n|

theorem Place.bounded (u : Place S K w) (s : ShortRange d m b) :
    Clean w d m b := by
  intro n h
  have f := s n h
  rw [abs_eq_max_neg] at f
  unfold Bad
  apply u.small <;> omega

theorem Place.short (u : Place S K w) (s : ShortSpan d m b) :
    Clean w d m b := by
  apply u.bounded
  intro n h
  obtain ⟨x,y,z⟩ := s n h
  rw [abs_of_pos (by omega : 0 < linearJ d m n)]
  exact ⟨x,by omega,z⟩

variable [IsDomain S] [CharZero K]

theorem Place.choice (u : Place S K w) (p : Span d m b) (q : Span d m b')
    (l : 2 ≤ |b-b'|) (h : |b-b'| ≤ 499) :
    Clean w d m b ∨ Clean w d m b' := by
  by_contra! y
  obtain ⟨r,s⟩ := y
  unfold Clean at r s
  push Not at r s
  obtain ⟨n,c,e⟩ := r
  obtain ⟨n',f,g⟩ := s
  obtain ⟨a,t,v⟩ := p n c
  obtain ⟨a',t',v'⟩ := q n' f
  rw [abs_eq_max_neg] at l h
  have i : linearJ d m n-linearJ d m n' = 2*(n'-n) := by unfold linearJ; ring
  unfold Bad at e g
  rcases lt_or_ge n n' with z|z
  · apply u.separate g e <;> omega
  apply u.separate e g <;> omega

theorem Place.pair (u : Place S K w) (p : Span d m b) (q : Span d m b')
    (l : 2 ≤ |b-b'|) (h : |b-b'| ≤ 37) :
    Clean w d m b ∨ Clean w d m b' :=
  u.choice p q l (h.trans (by decide))

end
end EPI.Period
