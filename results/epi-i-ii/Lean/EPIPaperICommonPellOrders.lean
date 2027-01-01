import EPIPaperICommonPellEndpoints

/-! The same Pell step on ten arbitrary orders preserves the exact index -/

namespace EPI.TenTotals
section
set_option autoImplicit false
open BiranII Finset
variable {d b t S T : ℕ} {q : Fin 10 → ℕ}

section
/-! The same step on a full list is an integral reflection about the new mean -/
def totalQ (q : Fin 10 → ℕ) := ∑ i,q i

def shiftQ (d : ℕ) (q : Fin 10 → ℕ) := 6*d+2*totalQ q+18

def liftQ (d : ℕ) (q : Fin 10 → ℕ) (i : Fin 10) := shiftQ d q-q i

theorem stocked (d : ℕ) (q : Fin 10 → ℕ) (i : Fin 10) : q i < shiftQ d q := by
  have h : q i ≤ totalQ q := single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold shiftQ
  omega

theorem lift_add (d : ℕ) (q : Fin 10 → ℕ) (i : Fin 10) :
    liftQ d q i + q i = shiftQ d q :=
  Nat.sub_add_cancel (stocked d q i).le

theorem lift_pos (d : ℕ) (q : Fin 10 → ℕ) (i : Fin 10) : 0 < liftQ d q i :=
  Nat.sub_pos_of_lt (stocked d q i)

theorem lift_sum (d : ℕ) (q : Fin 10 → ℕ) :
    totalQ (liftQ d q) = nextS d (totalQ q) := by
  have h := sum_congr (s₂:=univ) rfl (fun i _ => lift_add d q i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  change totalQ (liftQ d q)+totalQ q = _ at h
  unfold shiftQ at h
  unfold nextS
  omega

theorem same_entries (d : ℕ) (q : Fin 10 → ℕ) (i j : Fin 10) :
    liftQ d q i = liftQ d q j ↔ q i = q j := by
  have h := lift_add d q i
  have k := lift_add d q j
  omega
end

section
/-! A uniform identity for every jet count under reflection -/
def expectedIndex (d : ℕ) (q : Fin 10 → ℕ) : ℤ := (tri (d+1):ℤ)-jetLength q

theorem one_count (d : ℕ) (q : Fin 10 → ℕ) (i : Fin 10) :
    2*tri (liftQ d q i)+(2*shiftQ d q+2)*q i =
      2*tri (q i)+shiftQ d q*(shiftQ d q+1) := by
  rw [tri_double,tri_double,← lift_add d q i]
  ring

theorem lift_counts (d : ℕ) (q : Fin 10 → ℕ) :
    2*jetLength (liftQ d q)+(2*shiftQ d q+2)*totalQ q =
      2*jetLength q+10*(shiftQ d q*(shiftQ d q+1)) := by
  have h := sum_congr (s₂:=univ) rfl (fun i _ => one_count d q i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at h
  exact h

theorem lift_index (d : ℕ) (q : Fin 10 → ℕ) :
    expectedIndex (nextD d (totalQ q)) (liftQ d q) = expectedIndex d q := by
  have h : tri (nextD d (totalQ q)+1)+jetLength q = tri (d+1)+jetLength (liftQ d q) := by
    have y := lift_counts d q
    have z := tri_double (nextD d (totalQ q)+1)
    unfold shiftQ at y
    unfold nextD at z ⊢
    linarith only [y,z,tri_double (d+1)]
  unfold expectedIndex
  omega
end

end
end EPI.TenTotals
