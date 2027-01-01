import EPI.PeriodRun
import EPI.Cert.Periods0
import EPI.Cert.Periods1
import EPI.Cert.Periods2
import EPI.Cert.Periods3
import EPI.Cert.Periods4
import EPI.Cert.Periods5
import EPI.Cert.Periods6
import EPI.Cert.Periods7
import EPI.Cert.Periods8
import EPI.Cert.Periods9

/-! Both signs from 3 through one million at one constant bound (5·10⁶+1)². The checks are kernel computations over natural numbers. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
namespace Residue

theorem million : Chain 999998 s₂ s₃ 3856974848447572946119 16163951634394768205273 :=
  Chain.join
    (Chain.join (Chain.join part0 part1) (Chain.join part2 (Chain.join part3 part4)))
    (Chain.join (Chain.join part5 part6) (Chain.join part7 (Chain.join part8 part9)))

theorem both {j : ℕ} (l : 3 ≤ j) (u : j ≤ 1000000) : Both j :=
  (million.correct initial).2 j (by omega) (by omega)

theorem neq {j A : ℕ} (l : 3 ≤ j) (u : j ≤ 1000000) (v : A ≤ cap) :
    2+(a^j+b^j) ≠ (A:R)*(a+b)^2 ∧ 2-(a^j+b^j) ≠ (A:R)*(a+b)^2 := by
  have h := both l u
  have k : (A:R).val ≤ cap := (Nat.mod_le A modulus).trans v
  constructor
  · intro e
    have x : (center:R)+term j = A := by
      rw [center_eq,term,← mul_add,e,mul_left_comm,unit,mul_one]
    exact (h.1.trans_le (x ▸ k : ((center:R)+term j).val ≤ cap)).false
  intro e
  have x : (center:R)-term j = A := by
    rw [center_eq,term,← mul_sub,e,mul_left_comm,unit,mul_one]
  rw [← x] at k
  exact (h.2.trans_le k).false

end Residue

end
end EPI.Period
