import EPIPaperIEqualRayStrictNef
import EPI.Pell

/-! I, §§1 and 9. Even an unbounded subsequence of the square
systems starting at (174,55) supplies the equal Nagata ray and all
off-strip systems. The full statement reduces to upper bounds
at integral points of the open strip. -/
namespace EPI.Ten.Nagata
open EPI.PolynomialJet EPIOneMarkedRees BiranII Module EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {n : Fin 10 → ℕ} {d m r S : ℕ}

open EPI.TenSmall EPI.Sextic EPI.Quartet.Criteria
variable {P : Fin 10 → K × K}


/-- The orbit in §1, with second term (6663,2107). -/
def ladder : ℕ → ℕ × ℕ
  | 0 => (174,55)
  | k+1 => (19*(ladder k).1 + 60*(ladder k).2 + 57,
      6*(ladder k).1 + 19*(ladder k).2 + 18)

theorem ladder_second : ladder 1 = (6663,2107) := by decide

theorem ladder_invariant (j : ℕ) :
    j+55 ≤ (ladder j).2 ∧ χ (ladder j).1 (ladder j).2 = 0 ∧
      3*(ladder j).1+3 ≤ 10*(ladder j).2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [ladder]
    simp only
    refine ⟨by omega,?_,by omega⟩
    push_cast
    exact (advance _ _).trans ih.2.1

theorem ladder_strip (j : ℕ) : Strip (ladder j).1 (ladder j).2 := by
  obtain ⟨a,b,c⟩ := ladder_invariant j
  have e := position (ladder j).1 (ladder j).2
  rw [b] at e
  unfold square κ at e
  have q : 3*((ladder j).1:ℤ)+3 ≤ 10*(ladder j).2 := by exact_mod_cast c
  exact ⟨by omega,by omega,by linarith,by linarith⟩

def LadderTests : Prop := ∀ J, ∃ j ≥ J,
  genericDim (orders (ladder j).2) ((ladder j).1+1) = 0

def StripUpper : Prop := ∀ d m : ℕ, Strip d m →
  genericDim (orders m) (d+1) ≤ (χ d m).toNat

def AllEqual : Prop := ∀ d m : ℕ, genericDim (orders m) (d+1) = (χ d m).toNat

theorem cofinal_of_ladder (t : LadderTests) : Cofinal := by
  intro u
  obtain ⟨j,l,v⟩ := t u
  have h := (ladder_invariant j).1
  have k : 10*(ladder j).2^2 < (ladder j).1^2 := by exact_mod_cast (ladder_strip j).2.2.1
  have a := (@below_iff (lastBelow (ladder j).2) _ (by omega : 0 < (ladder j).2)).mp le_rfl
  have b : lastBelow (ladder j).2 ≤ (ladder j).1 := by
    by_contra! z
    exact (a.trans k).not_ge (Nat.pow_le_pow_left z.le 2)
  refine ⟨(ladder j).2,by omega,?_⟩
  unfold EmptyTest
  by_contra! e
  exact (Nat.ne_of_gt (positive_higher (Nat.pos_of_ne_zero e) b)) v

theorem ladder_of_tail (M : ℕ)
    (t : ∀ d m : ℕ, M ≤ m → Strip d m →
      genericDim (orders m) (d+1) ≤ (χ d m).toNat) : LadderTests := by
  intro j
  let k := max M j
  obtain ⟨a,b,_⟩ := ladder_invariant k
  have y := t _ _ ((le_max_left M j).trans ((Nat.le_add_right k 55).trans a)) (ladder_strip k)
  rw [b] at y
  exact ⟨k,le_max_right M j,Nat.eq_zero_of_le_zero y⟩

theorem strip_iff_all : StripUpper ↔ AllEqual := by
  constructor
  · intro t
    have h := cofinal_of_ladder (ladder_of_tail 0 (fun d m _ => t d m))
    intro d m
    by_cases s : Strip d m
    · refine le_antisymm (t d m s) ?_
      rw [χ_pospart,← length_eq]
      exact expected_le _ _
    obtain ⟨p,g⟩ := very_general ℝ
    exact (g.minimum _ _).symm.trans (off_strip h g s)
  exact fun t d m _ => (t d m).le

end
end EPI.Ten.Nagata
