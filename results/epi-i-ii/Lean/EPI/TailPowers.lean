import EPI.TailDefinitions

/-! Solve the congruence (12.1). Adjustment by 38 repairs every inadmissible choice and preserves separation. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

def offset (s k : ℤ) := 38*k+19-24*s

def good (s k : ℤ) : Prop := s ≤ 3 ∨ -3*(s-3) ≤ k

instance (s k : ℤ) : Decidable (good s k) := by unfold good; infer_instance

structure Powers (d m s k a b : ℤ) : Prop where
  first : 19*a = s + 45*m - 14*d - 3*k
  even : 2 ∣ a
  second : b = 10*m - 3*d - 11*a - k

variable {d m s k a b : ℤ}

theorem Powers.recover (h : Powers d m s k a b) :
    EPI.Tail.s d m a b = s ∧ κ d m a b = k := by
  obtain ⟨c,_,v⟩ := h
  unfold EPI.Tail.s κ
  omega

def rounds (d m s : ℤ) :=
  let j := 13 * (s+45*m-14*d)
  j - 38 * ((offset s j + 722)/1444)

theorem rounds_ok (d m s : ℤ) :
    -722 ≤ offset s (rounds d m s) ∧ offset s (rounds d m s) < 722 ∧
    (s+45*m-14*d-3*rounds d m s)%38 = 0 := by
  dsimp only [rounds,offset]
  omega

theorem powers_of_congruence (h : (s+45*m-14*d-3*k)%38 = 0) :
    ∃ a b, Powers d m s k a b := by
  let a := (s+45*m-14*d-3*k)/19
  exact ⟨a,10*m - 3*d - 11*a - k,by unfold a;omega,by unfold a;omega,rfl⟩

theorem fail (h : -722 ≤ offset s k) (t : ¬ good s k) :
    4 ≤ s ∧ -16 ≤ k ∧ k ≤ -4 ∧ offset s k < -228 := by
  unfold good at t
  unfold offset at *
  omega

theorem steps (d m s : ℤ) :
    rounds d m (s+1) = rounds d m s + 13 ∨
    rounds d m (s+1) = rounds d m s - 25 := by
  obtain ⟨a,c,h⟩ := rounds_ok d m s
  obtain ⟨b,e,t⟩ := rounds_ok d m (s+1)
  unfold offset at *
  omega

theorem either (d m s : ℤ) :
    good s (rounds d m s) ∨ good (s+1) (rounds d m (s+1)) := by
  by_cases a : good s (rounds d m s)
  · exact Or.inl a
  have b := fail (rounds_ok d m s).1 a
  have c := (rounds_ok d m (s+1)).1
  have f := steps d m s
  right
  unfold offset good at *
  omega

def adjust (s k : ℤ) := if good s k then k else k + 38

theorem fix (d m s : ℤ) :
    let k := adjust s (rounds d m s)
    good s k ∧ -722 ≤ offset s k ∧ offset s k < 1216 ∧
    (s+45*m-14*d-3*k)%38 = 0 := by
  obtain ⟨a,b,c⟩ := rounds_ok d m s
  dsimp only [adjust]
  split
  · unfold offset at *
    exact ⟨by assumption,a,by omega,c⟩
  next h =>
    have t := fail a h
    unfold offset good at *
    omega

theorem gap (d m s : ℤ) :
    let k := adjust s (rounds d m s)
    let k' := adjust (s+1) (rounds d m (s+1))
    k'-k = -25 ∨ k'-k = 13 ∨ k'-k = 51 := by
  have t := steps d m s
  have u := (rounds_ok d m (s+1)).1
  dsimp only [adjust]
  split_ifs <;> try omega
  have j := fail (rounds_ok d m s).1 (by assumption)
  unfold offset at *
  omega

end
end EPI.Tail
