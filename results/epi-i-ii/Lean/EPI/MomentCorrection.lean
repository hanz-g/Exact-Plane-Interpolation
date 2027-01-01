import EPI.MomentGap

/-! The column correction gives the two moment inequalities with the same slack. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {K : Type*} [Field K] {a : ℕ} {e : ℤ} {L R : ℕ → ℤ}
    {q : ℕ → ℕ} {D : ℕ → K[X]}

def eta (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) : ℕ :=
  ∑ i ∈ range a, (-e-L i-R i-1).toNat

theorem eta_zero : eta a e L R = 0 ↔ ∀ i < a, -1 ≤ e+L i+R i := by
  rw [eta,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_range,Int.toNat_eq_zero]
  exact forall_congr' fun i => forall_congr' fun _ => by omega

theorem corrected_index (K : Type*) [Field K] (a : ℕ) (e : ℤ)
    (L R : ℕ → ℤ) (q : ℕ → ℕ) :
    (finrank K (Source K a e L R):ℤ)-finrank K (Target K a q) =
      balance a R (level a e L q) + eta a e L R := by
  rw [source_size,target_size,eta,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,level,euler]
  rw [sub_add_eq_add_sub,← sum_add_distrib]
  exact congrArg (· - _) (sum_congr rfl fun _ _ => by omega)

variable [CharZero K]

local instance (m : ℕ) : FiniteDimensional K (degreeLT K m) :=
  Module.Finite.equiv (degreeLTEquiv K m).symm

theorem Chain.slack (g : Chain a L D) (w : Nested a q) (e : ℤ) (R : ℕ → ℤ) :
    ∃ t : ℕ,
      finrank K (ker (taylorJets a e L R D q)) + t = excess a R (level a e L q) ∧
      finrank K (Target K a q ⧸ LinearMap.range (taylorJets a e L R D q)) + eta a e L R + t =
        shortage a R (level a e L q) := by
  have k := (taylorJets a e L R D q).finrank_range_add_finrank_ker
  have t := (LinearMap.range (taylorJets a e L R D q)).finrank_quotient_add_finrank
  have v := corrected_index K a e L R q
  have h := defect_identity a R (level a e L q)
  obtain ⟨u,p⟩ := Nat.exists_eq_add_of_le (g.rank_bounds w e R).1
  exact ⟨u,p.symm,by omega⟩

theorem Chain.sorted (g : Chain a L D) (w : Nested a q) (r : Decreasing a R) (e : ℤ) :
    finrank K (ker (taylorJets a e L R D q)) ≤
      ∑ i, (ordered a R i-ordered a (level a e L q) i).toNat ∧
    finrank K (Target K a q ⧸ LinearMap.range (taylorJets a e L R D q)) + eta a e L R ≤
      ∑ i, (ordered a (level a e L q) i-ordered a R i).toNat := by
  simp only [r.ordered]
  obtain ⟨t,h,u⟩ := g.slack w e R
  exact ⟨(Nat.le_add_right _ _).trans_eq h,(Nat.le_add_right _ _).trans_eq u⟩

theorem Chain.upper_columns (g : Chain a L D) (w : Nested a q) (r : Decreasing a R)
    (d : Dominates a (level a e L q) R) :
    Function.Surjective (taylorJets a e L R D q) ∧ ∀ i < a, -1 ≤ e+L i+R i := by
  refine ⟨g.upper w r d,eta_zero.mp ?_⟩
  obtain ⟨t,_,u⟩ := g.slack w e R
  rw [(shortage_zero r).mpr d] at u
  omega

end
end EPI.Moment.Line
