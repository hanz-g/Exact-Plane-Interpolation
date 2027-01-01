import EPIEllipticTraceCoefficients

/-! Only the top two Taylor coefficients can survive on a constant run. Valid in any characteristic. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S] {d j : ℕ}

def raw (ξ : R) (d j : ℕ) : R := (tracePoly (X+C ξ) d).coeff j

theorem raw_step (ξ : R) (d j : ℕ) :
    raw ξ (d+2) (j+1) = raw ξ (d+1) j + ξ*raw ξ (d+1) (j+1) - raw ξ d (j+1) := by
  unfold raw
  rw [tracePoly,add_mul,coeff_sub,coeff_add,coeff_X_mul,coeff_C_mul]

theorem raw_above (ξ : R) (a : d < j) : raw ξ d j = 0 := by
  induction d using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [raw,tracePoly,show (2:R[X]) = C 2 by rw [map_ofNat],coeff_C]
    simp [show j ≠ 0 by omega]
  | one => simp [raw,tracePoly,coeff_X,coeff_C,show j ≠ 0 by omega,show 1 ≠ j by omega]
  | more k t u =>
    cases j with
    | zero => omega
    | succ j => rw [raw_step,u (by omega),u (by omega),t (by omega),mul_zero,add_zero,sub_zero]

theorem raw_top (ξ : R) (d : ℕ) : raw ξ (d+1) (d+1) = 1 := by
  induction d with
  | zero => simp [raw,tracePoly]
  | succ k t => rw [raw_step,t,raw_above _ (by omega),raw_above _ (by omega)]; ring

theorem raw_second (ξ : R) (d : ℕ) : raw ξ (d+1) d = (d+1:R)*ξ := by
  induction d with
  | zero => simp [raw,tracePoly]
  | succ k t => rw [raw_step,t,raw_top,raw_above _ (by omega),Nat.cast_succ]; ring

theorem jet_succ (ξ : R) (d j : ℕ) : jet ξ (d+1) j = raw ξ (d+1) j := by
  simp [jet,grouped,raw]

theorem jet_above (ξ : R) (a : d < j) : jet ξ d j = 0 := by
  cases d with
  | zero => simp [jet,grouped,coeff_one,show j ≠ 0 by omega]
  | succ d => rw [jet_succ,raw_above _ a]

theorem jet_top (ξ : R) (d : ℕ) : jet ξ d d = 1 := by
  cases d with
  | zero => simp [jet,grouped]
  | succ d => rw [jet_succ,raw_top]

theorem jet_second (ξ : R) (a : 0 < d) : jet ξ d (d-1) = d*ξ := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [jet_succ,Nat.succ_sub_one,raw_second,Nat.cast_succ]

end
end EPI.Elliptic
