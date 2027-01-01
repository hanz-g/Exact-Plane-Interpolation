import EPI.CobleLattice

/-! The congruence modulo four gives all five possible weights of root masks. This includes signed exceptional coefficients without a nonnegativity hypothesis. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

def signBit (a : Div) (i : Ten) := decide (a.2 i % 2 = 1)

theorem countBits (p : Ten → Bool) :
    ((List.finRange 10).countP p : ℤ) = ∑ i, ((p i).toNat : ℤ) := by
  have l (L : List Ten) :
      (L.countP p : ℤ) = (L.map (fun i => ((p i).toNat : ℤ))).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.countP_cons,List.map_cons,List.sum_cons]
      cases p i <;> simp [ih,add_comm]
  rw [l]
  change (List.map (fun i => ((p i).toNat : ℤ)) (List.ofFn (id : Ten → Ten))).sum = _
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

theorem square_mod_four (z : ℤ) : 4 ∣ z^2 - z%2 := by
  rcases Int.emod_two_eq_zero_or_one z with h|h
  · let k := z / 2
    have e : z = 2*k := by unfold k;omega
    rw [h]
    exact ⟨k^2,by rw [e];ring⟩
  let k := z / 2
  have e : z = 2*k+1 := by unfold k;omega
  rw [h]
  exact ⟨k^2+k,by rw [e];ring⟩

theorem count_mod {a : Div} {m : ℕ} (x : bits m = signBit a) :
    (size m : ℤ) = ∑ i, a.2 i % 2 := by
  rw [size,x,countBits]
  apply sum_congr rfl
  intro i _
  rcases Int.emod_two_eq_zero_or_one (a.2 i) with h|h <;> simp [signBit,h]

theorem size_le (m : ℕ) : size m ≤ 10 := by
  simpa [size] using List.countP_le_length (p:=bits m) (l:=List.finRange 10)

theorem Root.weight {a : Div} (r : Root a) {m : ℕ} (x : bits m = signBit a) :
    (a.1 % 2 = 0 ∧ (size m = 2 ∨ size m = 6 ∨ size m = 10)) ∨
    (a.1 % 2 = 1 ∧ (size m = 3 ∨ size m = 7)) := by
  have t : (4:ℤ) ∣ (∑ i, a.2 i ^ 2) - size m := by
    rw [count_mod x,← sum_sub_distrib]
    exact dvd_sum fun i _ => square_mod_four _
  have h := r.neg
  rw [norm_formula] at h
  have l := size_le m
  have u := square_mod_four a.1
  omega

end
end EPI.Incidence.Coble
