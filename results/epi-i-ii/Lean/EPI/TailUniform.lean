import EPI.TailResidual
import EPI.TailElliptic

/-! Uniform numerical part of I, Proposition 12.1. The rational speed, exact floors, two residual budgets and elliptic alternatives belong to the same choice. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

structure Parameters (d m a b : ℤ) (z : ℚ) : Prop where
  even : 2 ∣ a
  fastPow : 2 ≤ a
  slowPow : 2 ≤ b
  den : b.toNat < z.den
  range : 1/3 < (z:ℝ) ∧ (z:ℝ) < 1/2
  interior : (a:ℝ)/2 < (z:ℝ)*b ∧ (z:ℝ)*b < (a:ℝ)-1
  tests : Sufficient d m a b (floorSum b z)
  residual : Residuals d m a b

structure Proposal (d m a b : ℤ) (z : ℚ) : Prop extends Parameters d m a b z where
  window : Window d m a b z

def Single (d m : ℤ) := ∃ a b z, Proposal d m a b z ∧ ShortSpan d m b

def Pair (d m : ℤ) := ∃ a b z a' b' z', Proposal d m a b z ∧ Proposal d m a' b' z' ∧
  Span d m b ∧ Span d m b' ∧ 2 ≤ |b-b'| ∧ |b-b'| ≤ 37

variable {d m a b : ℤ}

theorem Data.proposal (p : Data d m a b) : ∃ z : ℚ, Proposal d m a b z := by
  obtain ⟨z,u,_,w,t,g,j,x,y⟩ := p.witness
  have := p.a_bounds.1
  have := p.b_bounds.1
  exact ⟨z,⟨⟨p.choice.even,by omega,by omega,u,⟨g,j⟩,⟨x,y⟩,t,p.residuals⟩,w⟩⟩

theorem uniform_single (u : Strip d m) (t : 60000 ≤ m) (v : m < 200000) :
    Single d m := by
  obtain ⟨a,b,c⟩ := short_choice d v (center d m)
  have p : Data d m a b := ⟨u,t,c⟩
  obtain ⟨z,h⟩ := p.proposal
  exact ⟨a,b,z,h,p.short_span v⟩

theorem uniform_pair (u : Strip d m) (v : 200000 ≤ m) : Pair d m := by
  obtain ⟨a,b,a',b',i,j,c⟩ := long_choice d v (center d m)
  have p : Data d m a b := ⟨u,by omega,i⟩
  have q : Data d m a' b' := ⟨u,by omega,j⟩
  obtain ⟨z,h⟩ := p.proposal
  obtain ⟨w,g⟩ := q.proposal
  refine ⟨a,b,z,a',b',w,h,g,p.span,q.span,?_,?_⟩ <;> rw [abs_eq_max_neg] <;> omega

theorem uniform (u : Strip d m) (t : 60000 ≤ m) : Single d m ∨ Pair d m := by
  rcases lt_or_ge m 200000 with v|v
  · exact Or.inl (uniform_single u t v)
  · exact Or.inr (uniform_pair u v)

end
end EPI.Tail
