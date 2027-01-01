import EPI.Hensel
import EPIPaperISexticActualE0FiveLiftRosterCore

/-! The original two ratios, the first coordinates and all rotations
lift to one characteristic-zero DVR. No residue map on a field is used. -/
namespace EPI.Roster
open Polynomial PaperIFiveSextic PaperISexticLift EPIPaperISexticProj
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime1021⟩

abbrev R := ℤ_[1021]
abbrev π : R →+* F := PadicInt.toZMod

def ratio (i : Fin 2) : F := if i = 0 then 22 else 97
def quarticPoly (S : Type*) [CommRing S] : S[X] := quartic X

theorem reduce_quartic : (quarticPoly R).map π = quarticPoly F := by
  simp [quarticPoly,quartic]

theorem at_quartic {S : Type*} [CommRing S] (a : S) :
    (quarticPoly S).eval a = quartic a := by
  simp [quarticPoly,quartic]

theorem at_quartic_deriv {S : Type*} [CommRing S] (a : S) :
    (derivative (quarticPoly S)).eval a = 4*a^3 - 261*a^2 - 174*a - 87 := by
  unfold quarticPoly quartic
  norm_num [derivative_mul,derivative_pow]
  ring

theorem ratio_simple : ∀ i, quartic (ratio i) = 0 ∧
    4*(ratio i)^3 - 261*(ratio i)^2 - 174*(ratio i) - 87 ≠ 0 ∧
    ratio i * baseA i = baseB i ∧
    (baseA i)^5 * U (ratio i) = 1 ∧ 5*(baseA i)^4 * U (ratio i) ≠ 0 := by
  decide +kernel

theorem lifted_ratio (i : Fin 2) :
    ∃! r : R, quartic r = 0 ∧ π r = ratio i := by
  have h := PadicLift.simple (quarticPoly R) (ratio i)
  change ((quarticPoly R).map π).eval (ratio i) = 0 →
    (derivative ((quarticPoly R).map π)).eval (ratio i) ≠ 0 →
    ∃! r : R, (quarticPoly R).eval r = 0 ∧ π r = ratio i at h
  simp only [reduce_quartic,at_quartic,at_quartic_deriv] at h
  exact h (ratio_simple i).1 (ratio_simple i).2.1

def fifthPoly {S : Type*} [CommRing S] (u : S) : S[X] := X^5 * C u - 1

theorem eval_fifth {S : Type*} [CommRing S] (u a : S) :
    (fifthPoly u).eval a = a^5 * u - 1 := by
  simp only [fifthPoly,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one]

theorem deriv_fifth {S : Type*} [CommRing S] (u a : S) :
    (derivative (fifthPoly u)).eval a = 5*a^4*u := by
  norm_num [fifthPoly,derivative_mul,derivative_pow]
  exact mul_comm _ _

theorem lift_fifth (u : R) (x : F) (h : x^5 * π u = 1) (d : 5*x^4*π u ≠ 0) :
    ∃! a : R, a^5*u = 1 ∧ π a = x := by
  have he : (fifthPoly u).map π = fifthPoly (π u) := by simp [fifthPoly]
  have z := PadicLift.simple (fifthPoly u) x
    (by rw [show PadicLift.red = π from rfl,he,eval_fifth,h,sub_self])
    (by rw [show PadicLift.red = π from rfl,he,deriv_fifth];exact d)
  simpa only [eval_fifth,sub_eq_zero] using z

theorem lift_seed (i : Fin 2) {r : R} (hr : π r = ratio i) :
    ∃! a : R, a^5 * U r = 1 ∧ π a = baseA i := by
  have e : π (U r) = U (ratio i) := by simp [U,hr]
  apply lift_fifth
  · rw [e];exact (ratio_simple i).2.2.2.1
  · rw [e];exact (ratio_simple i).2.2.2.2

theorem lift_rotation (j : Fin 5) :
    ∃! z : R, z^5 = 1 ∧ π z = rho j := by
  have a : ∀ k, 5*rho k^4 ≠ 0 := by decide +kernel
  simpa only [mul_one] using lift_fifth 1 (rho j)
    (by rw [map_one,mul_one,roots_fifth]) (by rw [map_one,mul_one];exact a j)

theorem exists_roster : Nonempty (ActualE0FiveLiftRoster R π) := by
  choose r hq ht using fun i => (lifted_ratio i).exists
  choose a ha hb using fun i => (lift_seed i (ht i)).exists
  choose z hz hd using fun j => (lift_rotation j).exists
  refine ⟨⟨a,r,z,ha,hq,hz,hb,fun i => ?_,hd⟩⟩
  rw [map_mul,ht,hb]
  exact (ratio_simple i).2.2.1

def roster : ActualE0FiveLiftRoster R π := Classical.choice exists_roster

end
end EPI.Roster
