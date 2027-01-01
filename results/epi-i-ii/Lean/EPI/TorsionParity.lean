import EPI.TorsionGenerator

/-! No odd multiple has a nonzero restriction. A nonzero restriction at any even multiple forces a nonzero restriction for the double class. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {x : Fin 2 → K} {y : Fin 2 → L}

variable {k d n : ℕ}

variable (t : Frame p v w a f g x y)
include t

theorem Frame.odd (n : ℕ) : tower w g a (n*2+1) 0 = ⊥ := by
  let := in_domain t.prime
  obtain ⟨z,m,q,_⟩ := t.generator
  obtain ⟨b,l⟩ := t.test (k:=1) (by decide)
  obtain ⟨c,r⟩ := t.test (k:=n*2+1) (by omega)
  obtain ⟨i,_,v'⟩ := r (b+c) (by omega)
  have j := stable_shift t.left t.prime m q (l (b+c) (by omega)).1 i
  have e : ∀ s ∈ tower v f a 1 0, s = 0 := by
    rw [first_zero t.left t.first]
    exact fun _ u => Submodule.mem_bot _ |>.mp u
  by_contra h
  exact v'.odd (strict_first t.left t.direction) e j (defect_of_base t.null.degree.le _ _ h)

theorem Frame.even [CharZero K] (n : ℕ) (h : tower w g a (n*2+2) 0 ≠ ⊥) :
    tower w g a 2 0 ≠ ⊥ := by
  let := in_domain t.prime
  obtain ⟨z,m,q,o⟩ := t.generator
  obtain ⟨b,l⟩ := t.test (k:=2) (by decide)
  obtain ⟨c,r⟩ := t.test (k:=n*2+2) (by omega)
  let d := b+c
  let j := (n+1)*d
  have i : d ≤ j := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨_,_,u⟩ := l d (by unfold d;omega)
  obtain ⟨e,e',t'⟩ := r j (by change b+c ≤ j at i;omega)
  obtain ⟨a₁,a₂,_⟩ := l j (by change b+c ≤ j at i;omega)
  have s := stable_shift t.left t.prime m q a₁ e
  have s' := stable_shift t.left t.prime m q a₂ e'
  have P : ∀ r ∈ tower w g a 2 d, r^(n+1) ∈ tower w g a (n*2+2) j := by
    intro r l'
    simpa only [add_mul,one_mul,j] using tower_power t.null.degree.le l' (n+1)
  obtain ⟨b₁,h₁,h₂⟩ := u.even (strict_second t.left t.direction t.full) m q o t' s s' P
    (defect_of_base t.null.degree.le y j h)
  exact (Submodule.ne_bot_iff _).mpr
    ⟨b₁,(strict_second t.right t.direction' t.full').origin h₁,h₂⟩

end
end EPI.Incidence.Coble.Torsion
