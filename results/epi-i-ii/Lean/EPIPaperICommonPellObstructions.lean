import EPIPaperICommonFourPairs

/-! Prescribed square sums and the two Pell obstructions for integral null classes -/

namespace EPI.TenTotals
section
set_option autoImplicit false
open BiranII Finset
variable {d b t S T : ℕ} {q : Fin 10 → ℕ}

section
/-! A complete interval of squared lengths of ten orders at every total above three times the degree -/
def lowSquare (S : ℕ) := ∑ i, list S i^2

theorem twice_length (q : Fin 10 → ℕ) :
    2*jetLength q = (∑ i, q i^2)+∑ i,q i := by
  rw [jetLength,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [tri_double];ring

theorem min_square (S : ℕ) : 2*cost S = lowSquare S+S := by
  rw [← cost_list,twice_length,total]
  rfl

theorem residue (S : ℕ) :
    10*lowSquare S = S^2+S%10*(10-S%10) := by
  have a := split_square S
  have y := congrArg (fun i : ℕ => (i:ℤ)) (min_square S)
  push_cast at y a
  zify [show S%10 ≤ 10 by omega]
  linarith only [a,y]

theorem square_room (u : 3*d ≤ S) : d^2 ≤ lowSquare S + 2*(S/10)^2 := by
  by_cases t : S < 30
  · have k : ∀ n : Fin 30, (n.val/3)^2+n.val ≤ 2*cost n.val + 2*(n.val/10)^2 :=
      by decide +kernel
    have z : (S/3)^2+S ≤ 2*cost S+2*(S/10)^2 := k ⟨S,t⟩
    have e := Nat.pow_le_pow_left (show d ≤ S/3 by omega) 2
    have a := min_square S
    omega
  have h := Nat.pow_le_pow_left (show S ≤ 13*(S/10) by omega) 2
  have a := Nat.pow_le_pow_left u 2
  have g := residue S
  linarith only [h,a,g,show 0 ≤ S%10*(10-S%10) from Nat.zero_le _,Nat.zero_le ((S/10)^2)]

theorem square_minimum (e : ∑ i, q i = S) : lowSquare S ≤ ∑ i,q i^2 := by
  have u := minimum q
  rw [e] at u
  have a := twice_length q
  rw [e] at a
  have b := min_square S
  omega

theorem square_iff (u : 3*d ≤ S) (a : T ≤ d^2) :
    (∃ q : Fin 10 → ℕ, (∑ i, q i) = S ∧ (∑ i,q i^2) = T) ↔
      lowSquare S ≤ T ∧ T%2 = S%2 := by
  have c := min_square S
  constructor
  · rintro ⟨v,h,r⟩
    have y := twice_length v
    have g := square_minimum h
    omega
  rintro ⟨k,m⟩
  obtain ⟨t,f⟩ : ∃ t, T = lowSquare S+2*t := ⟨(T-lowSquare S)/2,by omega⟩
  obtain ⟨v,h,p⟩ := realize S t (by have := square_room u;omega)
  exact ⟨v,h,by have := twice_length v;omega⟩
end

section
/-! Two Pell obstructions and no others to an integral null vector above the anticanonical slope -/
theorem residue_choices (S : ℕ) :
    let z := S%10*(10-S%10)
    z=0 ∨ z=9 ∨ z=16 ∨ z=21 ∨ z=24 ∨ z=25 := by
  have k : ∀ j : Fin 10, let z := j.val*(10-j.val)
                         z=0 ∨ z=9 ∨ z=16 ∨ z=21 ∨ z=24 ∨ z=25 := by decide
  exact k ⟨S%10,by omega⟩

theorem gap_choices (p : T%2 = S%2) :
    lowSquare S ≤ T ↔ S^2 ≤ 10*T ∧ S^2+1 ≠ 10*T ∧ S^2+4 ≠ 10*T ∧ S^2+5 ≠ 10*T := by
  have g := residue S
  have h := min_square S
  have a := residue_choices S
  dsimp only at a
  omega

theorem square_mod_eight (n : ℕ) : n^2%8=0 ∨ n^2%8=1 ∨ n^2%8=4 := by
  have u : ∀ j : Fin 8, j.val^2%8=0 ∨ j.val^2%8=1 ∨ j.val^2%8=4 := by decide
  rw [Nat.pow_mod]
  exact u ⟨n%8,by omega⟩

theorem square_mod_two (n : ℕ) : n^2%2=n%2 := by
  rw [Nat.pow_mod]
  have u : ∀ j : Fin 2, j.val^2%2=j.val := by decide
  exact u ⟨n%2,by omega⟩

/-- The condition is independent of the field and of interpolation. -/
theorem null_iff (p : 3*d ≤ S) :
    (∃ q : Fin 10 → ℕ, (∑ i, q i) = S ∧ (∑ i,q i^2) = d^2) ↔
      d%2 = S%2 ∧ S^2 ≤ 10*d^2 ∧ S^2+1 ≠ 10*d^2 ∧ S^2+4 ≠ 10*d^2 := by
  have k : S^2+5 ≠ 10*d^2 := by
    have := square_mod_eight S
    have := square_mod_eight d
    omega
  rw [square_iff p le_rfl]
  constructor
  · rintro ⟨h,f⟩
    obtain ⟨a,b,c,_⟩ := (gap_choices f).mp h
    exact ⟨(square_mod_two d).symm.trans f,a,b,c⟩
  rintro ⟨m,a,b,c⟩
  have f := (square_mod_two d).trans m
  exact ⟨(gap_choices f).mpr ⟨a,b,c,k⟩,f⟩
end

end
end EPI.TenTotals
