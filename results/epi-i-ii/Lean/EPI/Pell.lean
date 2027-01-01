import EPI.Strip

/-! All nonnegative pairs for which the ten equal jets give a square
matrix. This classifies the dimensions, without asserting maximal rank. -/
namespace EPI.Sextic
open BiranII
set_option autoImplicit false

theorem χ_twice (d m : ℤ) : 2 * χ d m = (d+1)*(d+2) - 10*m*(m+1) := by
  rw [position]
  unfold square κ
  ring

theorem χ_nat (D m : ℕ) :
    χ D m = (tri (D+1) : ℤ) - 10 * (tri m : ℤ) := by
  have a := congrArg (fun z : ℕ => (z : ℤ)) (tri_double (D+1))
  have b := congrArg (fun z : ℕ => (z : ℤ)) (tri_double m)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at a b
  have h := χ_twice D m
  nlinarith

theorem pell (d m : ℤ) :
    χ d m = 0 ↔ (2*d+3)^2 + 9 = 10*(2*m+1)^2 := by
  have := χ_twice d m
  constructor <;> intro h <;> nlinarith

theorem square_count (D m : ℕ) : tri (D+1) = 10*tri m ↔
    (2*D+3)^2 + 9 = 10*(2*m+1)^2 := by
  have a := pell (D : ℤ) m
  rw [χ_nat,sub_eq_zero] at a
  exact_mod_cast a

def nextD (d m : ℤ) := 19*d+60*m+57
def nextM (d m : ℤ) := 6*d+19*m+18

theorem advance (d m : ℤ) : χ (nextD d m) (nextM d m) = χ d m := by
  have a := χ_twice (nextD d m) (nextM d m)
  have b := χ_twice d m
  unfold nextD nextM at *
  linarith

theorem backward (d m : ℤ) :
    nextD (r d m - 3) (x d m) = d ∧ nextM (r d m - 3) (x d m) = m := by
  unfold nextD nextM r x
  omega

inductive Orbit : ℤ → ℤ → Prop where
  | one : Orbit 3 1
  | six : Orbit 19 6
  | twelve : Orbit 38 12
  | step {d m} : Orbit d m → Orbit (nextD d m) (nextM d m)

variable {d m : ℤ}

theorem Orbit.zero (o : Orbit d m) : χ d m = 0 := by
  induction o with
  | one | six | twelve => decide
  | step o ih => rw [advance,ih]

theorem bounds (hd : 0 ≤ d) (hm : 0 ≤ m) (hc : χ d m = 0) :
    0 < m ∧ 3*m ≤ d ∧ 0 ≤ x d m := by
  have e := χ_twice d m
  rw [hc] at e
  have mp : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    rw [this] at e
    nlinarith
  refine ⟨mp,?_,?_⟩
  · by_contra! h
    have a := mul_le_mul (show d+1 ≤ 3*m by omega) (show d+2 ≤ 3*m+1 by omega)
      (by omega) (by omega)
    nlinarith
  · unfold x
    by_contra! h
    have a := mul_le_mul (show 19*m+7 ≤ 6*(d+1) by omega)
      (show 19*m+13 ≤ 6*(d+2) by omega) (by omega) (by omega)
    nlinarith

theorem small (hd : 0 ≤ d) (hm : 0 ≤ m) (hc : χ d m = 0) (h : m ≤ 12) :
    (d = 3 ∧ m = 1) ∨ (d = 19 ∧ m = 6) ∨ (d = 38 ∧ m = 12) := by
  obtain ⟨mp,lo,hi⟩ := bounds hd hm hc
  unfold x at hi
  have e := χ_twice d m
  rw [hc] at e
  rcases show d = 3*m ∨ d = 3*m+1 ∨ d = 3*m+2 by omega with h₀|h₀|h₀
  · rw [h₀] at e
    have a : (m-1)*(m+2) = 0 := by linarith
    rcases mul_eq_zero.mp a with a|a <;> omega
  · rw [h₀] at e
    have a : (m-6)*(m+1) = 0 := by linarith
    rcases mul_eq_zero.mp a with a|a <;> omega
  · rw [h₀] at e
    have a : (m-12)*(m+1) = 0 := by linarith
    rcases mul_eq_zero.mp a with a|a <;> omega

theorem descend (hd : 0 ≤ d) (hm : 12 < m) (hc : χ d m = 0) :
    0 ≤ r d m - 3 ∧ 0 ≤ x d m ∧ x d m < m ∧ χ (r d m-3) (x d m) = 0 := by
  obtain ⟨_,lo,hi⟩ := bounds hd (by omega) hc
  have e := χ_twice d m
  rw [hc] at e
  refine ⟨?_,hi,?_,?_⟩
  · unfold r
    by_contra! h
    have a := mul_le_mul (show 19*(d+1) ≤ 60*m+21 by omega)
      (show 19*(d+2) ≤ 60*m+40 by omega) (by omega) (by omega)
    nlinarith [mul_pos (show 0 < m-12 by omega) (show 0 < 10*m+70 by omega)]
  · unfold x
    by_contra! h
    rw [show d = 3*m by omega] at e
    nlinarith
  · rw [← advance,(backward d m).1,(backward d m).2,hc]

theorem orbit_iff {d m : ℤ} (hd : 0 ≤ d) (hm : 0 ≤ m) :
    χ d m = 0 ↔ Orbit d m := by
  refine ⟨fun hc => ?_,Orbit.zero⟩
  by_cases h : m ≤ 12
  · rcases small hd hm hc h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .one
    · exact .six
    · exact .twelve
  obtain ⟨hr,hx,lt,he⟩ := descend hd (by omega) hc
  have g := Orbit.step ((orbit_iff hr hx).mp he)
  rwa [(backward d m).1,(backward d m).2] at g
termination_by m.toNat
decreasing_by omega

end EPI.Sextic
