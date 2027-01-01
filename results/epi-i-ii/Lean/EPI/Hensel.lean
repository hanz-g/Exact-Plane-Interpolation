import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-! A simple root of the reduced polynomial lifts uniquely in the same
residue class of the ring of p-adic integers. -/
namespace EPI.PadicLift
open Polynomial
noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)]

abbrev red : ℤ_[p] →+* ZMod p := PadicInt.toZMod

theorem vanishes {a : ℤ_[p]} : red a = 0 ↔ ‖a‖ < 1 := by
  rw [red,← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

theorem unit_iff {a : ℤ_[p]} : red a ≠ 0 ↔ IsUnit a := by
  rw [Ne,vanishes,← PadicInt.not_isUnit_iff,not_not]

theorem simple (f : ℤ_[p][X]) (x : ZMod p)
    (h : (f.map red).eval x = 0) (d : (derivative (f.map red)).eval x ≠ 0) :
    ∃! a : ℤ_[p], f.eval a = 0 ∧ red a = x := by
  let z : ℤ_[p] := (x.val : ℤ_[p])
  have e : red z = x := by rw [show z = (x.val : ℤ_[p]) from rfl,map_natCast,ZMod.natCast_zmod_val]
  have hv : ‖f.eval z‖ < 1 := by
    rw [← vanishes,← eval_map_apply,e]
    exact h
  have hd : ‖(derivative f).eval z‖ = 1 := by
    rw [← PadicInt.isUnit_iff,← unit_iff,← eval_map_apply,e,← derivative_map]
    exact d
  have eq (a : ℤ_[p]) : red a = x ↔ ‖a-z‖ < 1 := by
    rw [← vanishes,map_sub,e,sub_eq_zero]
  have hnorm : ‖aeval z f‖ < ‖aeval z (derivative f)‖^2 := by
    change ‖f.eval z‖ < ‖(derivative f).eval z‖^2
    rwa [hd,one_pow]
  obtain ⟨a,ha,haz,_,unique⟩ := hensels_lemma hnorm
  change ‖a-z‖ < ‖(derivative f).eval z‖ at haz
  rw [hd] at haz
  refine ⟨a,⟨ha,(eq a).mpr haz⟩,?_⟩
  intro b hb
  apply unique b hb.1
  change ‖b-z‖ < ‖(derivative f).eval z‖
  rw [hd]
  exact (eq b).mp hb.2

end
end EPI.PadicLift
