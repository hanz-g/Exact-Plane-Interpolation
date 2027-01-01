import EPIPaperICommonBalancedIndex

/-! A direct integer formula for the last total and sharp square bounds -/

namespace EPI.TenTotals
section
set_option autoImplicit false
open BiranII Finset
variable {d b t S T : ℕ} {q : Fin 10 → ℕ}

section
/-! The largest complete block of ten orders, using the natural square root -/
def available (d : ℕ) := d*(d+3)

def charge (b t : ℕ) := 10*b*(b+1) + t*(2*(b+1))

def block (d : ℕ) := (Nat.sqrt (10*available d+25) - 5)/10

def extra (d : ℕ) := (available d - 10*block d*(block d+1))/(2*(block d+1))

def answer (d : ℕ) := 10*block d + extra d

theorem block_iff (d b : ℕ) : b ≤ block d ↔ 10*b*(b+1) ≤ available d := by
  have t : 5 ≤ Nat.sqrt (10*available d+25) := Nat.le_sqrt.mpr (by omega)
  rw [block,Nat.le_div_iff_mul_le (by decide),
    show b*10 ≤ (10*available d+25).sqrt - 5 ↔
      10*b+5 ≤ (10*available d+25).sqrt by rw [Nat.mul_comm b]; omega,Nat.le_sqrt]
  constructor <;> intro p <;> linarith only [p]

theorem block_lower (d : ℕ) : 10*block d*(block d+1) ≤ available d :=
  (block_iff d _).mp le_rfl

theorem block_upper (d : ℕ) : available d < 10*(block d+1)*(block d+1+1) :=
  lt_of_not_ge fun p => (Nat.lt_succ_self _).not_ge ((block_iff d _).mpr p)

theorem extra_iff (d t : ℕ) : t ≤ extra d ↔ charge (block d) t ≤ available d := by
  have a := block_lower d
  rw [extra,Nat.le_div_iff_mul_le (by omega),charge]
  omega

theorem extra_lt (d : ℕ) : extra d < 10 := by
  by_contra! y
  have p := (extra_iff d 10).mp y
  rw [charge] at p
  linarith only [p,block_upper d]
end

section
/-! One integer square root and division give the last positive balanced index -/
theorem double_cost (S : ℕ) : 2*cost S = charge (S/10) (S%10) := by
  unfold cost charge
  linarith only [tri_double (S/10)]

theorem double_available (d : ℕ) : 2*tri (d+1) = available d + 2 := by
  rw [tri_double,available]
  ring

theorem index_iff : 0 < index d S ↔ charge (S/10) (S%10) ≤ available d := by
  rw [index_pos,← double_cost]
  have h := double_available d
  omega

theorem parts (d : ℕ) : answer d/10 = block d ∧ answer d%10 = extra d := by
  have t := extra_lt d
  unfold answer
  omega

theorem positive (d : ℕ) : 0 < index d (answer d) := by
  rw [index_iff,(parts d).1,(parts d).2]
  exact (extra_iff d _).mp le_rfl

theorem last_iff : 0 < index d S ↔ S ≤ answer d := by
  refine ⟨fun p => ?_,fun p =>
    index_pos.mpr ((strict.monotone p).trans_lt (index_pos.mp (positive d)))⟩
  rw [index_iff] at p
  have u : S/10 ≤ block d :=
    (block_iff d _).mpr (le_trans (Nat.le_add_right _ _) p)
  rcases u.eq_or_lt with e|e
  · rw [e] at p
    have v := (extra_iff d _).mpr p
    unfold answer
    omega
  unfold answer
  omega

theorem greatest (d : ℕ) : IsGreatest {S | 0 < index d S} (answer d) :=
  ⟨positive d,fun _ p => last_iff.mp p⟩

theorem sample : answer 7182714 = 22713735 ∧ block 7182714 = 2271373 ∧ extra 7182714 = 5 :=
  by decide +kernel
end

section
/-! Completing the square isolates the exact remainder and a necessary bound for failure -/
theorem split_square (S : ℕ) :
    ((S:ℤ)+5)^2 = 20*cost S + (((S%10:ℕ):ℤ)-5)^2 := by
  have p : (S:ℤ) = 10*((S/10:ℕ):ℤ)+((S%10:ℕ):ℤ) := by omega
  have h := congrArg (fun i : ℕ => (i:ℤ)) (double_cost S)
  simp only [charge,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
  rw [p]
  linarith only [h]

theorem boundary (p : index d S ≤ 0) :
    10*d*(d+3)+20 ≤ (S+5)^2 := by
  have t := double_available d
  have e : tri (d+1) ≤ cost S := le_of_not_gt fun c => p.not_gt (index_pos.mpr c)
  have k : 10*d*(d+3)+20 ≤ 20*cost S := by
    rw [available] at t
    linarith only [e,t]
  have u : 20*(cost S:ℤ) ≤ ((S:ℤ)+5)^2 := by
    rw [split_square]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact k.trans (by exact_mod_cast u)

theorem upper (p : 0 < index d S) : (S+5)^2 ≤ 10*d*(d+3)+25 := by
  have y := (index_iff.mp p)
  rw [← double_cost,available] at y
  have f : 20*(cost S:ℤ) ≤ 10*(d:ℤ)*(d+3) := by
    exact_mod_cast (show 20*cost S ≤ 10*d*(d+3) by linarith only [y])
  have v : ((S:ℤ)+5)^2 ≤ 10*(d:ℤ)*(d+3)+25 := by
    rw [split_square]
    have b : 0 ≤ ((S%10:ℕ):ℤ)*(10-((S%10:ℕ):ℤ)) := mul_nonneg (by omega) (by omega)
    linarith only [f,b]
  exact_mod_cast v
end

end
end EPI.TenTotals
