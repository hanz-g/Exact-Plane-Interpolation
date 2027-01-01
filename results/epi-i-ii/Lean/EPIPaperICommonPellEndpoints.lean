import EPIPaperICommonBalancedRoot

/-! A common recurrence at both endpoints of the balanced transition -/

namespace EPI.TenTotals
section
set_option autoImplicit false
open BiranII Finset
variable {d b t S T : ℕ} {q : Fin 10 → ℕ}

section
/-! The Pell step preserves the balanced index in every residue class -/
def nextD (d S : ℕ) := 19*d+6*S+57
def nextS (d S : ℕ) := 60*d+19*S+180

theorem complete_square (d S : ℕ) :
    20*index d S = 10*(d:ℤ)*(d+3)+20-((S:ℤ)+5)^2+(((S%10:ℕ):ℤ)-5)^2 := by
  have v := Incidence.Coble.cast_tri (d+1)
  rw [Nat.cast_add,Nat.cast_one] at v
  unfold index
  linarith only [v,split_square S]

theorem reflected (d S : ℕ) : (((nextS d S%10:ℕ):ℤ)-5)^2 = (((S%10:ℕ):ℤ)-5)^2 := by
  unfold nextS
  have h : (((60*d+19*S+180)%10:ℕ):ℤ)-5 = (((S%10:ℕ):ℤ)-5) ∨
      (((60*d+19*S+180)%10:ℕ):ℤ)-5 = -(((S%10:ℕ):ℤ)-5) := by omega
  rcases h with p|p <;> rw [p]
  exact neg_sq _

theorem preserved (d S : ℕ) : index (nextD d S) (nextS d S) = index d S := by
  have h := complete_square (nextD d S) (nextS d S)
  rw [reflected] at h
  apply mul_left_cancel₀ (show (20:ℤ) ≠ 0 by decide)
  rw [h,complete_square]
  simp only [nextD,nextS,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem last_one (h : index d S = 1) : answer d = S := by
  have y := last_iff.mp (show 0 < index d S by omega)
  by_contra! t
  have v := strict (show S < answer d by omega)
  have l := index_pos.mp (positive d)
  unfold index at h
  omega

theorem first_zero (h : index d S = 0) : answer d+1 = S := by
  have y : answer d < S := lt_of_not_ge fun e => (last_iff.mpr e).ne' h
  by_contra! t
  have v := strict (show answer d+1 < S by omega)
  have l : 0 < index d (answer d+1) := index_pos.mpr (by unfold index at h;omega)
  exact (Nat.lt_succ_self _).not_ge (last_iff.mp l)
end

section
/-! Two cofinal integer families on opposite sides of the real transition -/
def Trace (d S e : ℕ) := 10*d*(d+3)+25 = (S+5)^2+e

theorem step_trace {e : ℕ} (h : Trace d S e) : Trace (nextD d S) (nextS d S) e := by
  unfold Trace nextD nextS
  unfold Trace at h
  linarith only [h]

theorem arbitrarily_large {e : ℕ} (a : Trace d S e) (N : ℕ) :
    ∃ v w : ℕ, N ≤ v ∧ Trace v w e ∧ index v w = index d S := by
  induction N with
  | zero => exact ⟨d,S,Nat.zero_le _,a,rfl⟩
  | succ n ih =>
    obtain ⟨v,w,h,u,z⟩ := ih
    exact ⟨nextD v w,nextS v w,by unfold nextD;omega,step_trace u,(preserved v w).trans z⟩

theorem lower_sequence (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ Trace d (answer d) 0 ∧ index d (answer d) = 1 := by
  obtain ⟨v,w,h,u,z⟩ := arbitrarily_large (show Trace 0 0 0 by rfl) N
  have p : index v w = 1 := z.trans (by decide +kernel)
  exact ⟨v,h,by rwa [last_one p],by rwa [last_one p]⟩

theorem upper_sequence (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ Trace d (answer d+1) 5 ∧ index d (answer d+1) = 0 := by
  obtain ⟨v,w,h,u,z⟩ := arbitrarily_large (show Trace 8 25 5 by rfl) N
  have p : index v w = 0 := z.trans (by decide +kernel)
  exact ⟨v,h,by rwa [first_zero p],by rwa [first_zero p]⟩
end

end
end EPI.TenTotals
