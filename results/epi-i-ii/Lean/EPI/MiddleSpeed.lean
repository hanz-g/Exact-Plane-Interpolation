import EPI.MiddleEuclid

/-! Evaluate the rational speeds in lowest terms. The integer calculation recovers the real floor sum, including ties. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

variable {a b i j n m p q r t : ℕ}

def speed (p q : ℕ) : ℚ := (p:ℚ)/q

theorem cast_speed (p q : ℕ) : ((speed p q:ℚ):ℝ) = (p:ℝ)/q := by
  rw [speed,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]

theorem denominator (u : 0 < q) (h : p.Coprime q) : (speed p q).den = q := by
  have i := Rat.den_div_eq_of_coprime (a:=(p:ℤ)) (b:=(q:ℤ))
    (by exact_mod_cast u) (by simpa)
  simp only [Int.cast_natCast,Int.natCast_inj] at i
  exact i

theorem real_floor (p q i : ℕ) :
    ⌊(speed p q:ℝ)+i*(speed p q:ℝ)⌋ = (((p*i+p)/q:ℕ):ℤ) := by
  rw [cast_speed,show (p:ℝ)/q+i*((p:ℝ)/q) = ((p*i+p:ℕ):ℝ)/q by push_cast;ring,
    Int.floor_div_natCast,Int.floor_natCast,Int.natCast_div]

theorem sum_exact (u : 0 < q) (p b : ℕ) :
    floorSum b (speed p q) = (evaluate b q p p:ℤ) := by
  rw [evaluate_eq u,floorSum,Int.toNat_natCast,floors,Nat.cast_sum]
  exact sum_congr rfl fun i _ => real_floor p q i

theorem example_floor :
    floorSum 195 (speed 5871232 15019875) = 7372 := by
  rw [show (195:ℤ) = ((195:ℕ):ℤ) by rfl,sum_exact (by decide)]
  decide +kernel

end
end EPI.Tail.Middle
