import EPI.IncidenceLifting
import Mathlib.NumberTheory.Padics.RingHoms

/-! Completeness and the exact modulus of each residue homomorphism over the p-adic integers. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

variable {p : ℕ} [Fact (Nat.Prime p)]

theorem adic : Complete (p : ℤ_[p]) := by
  constructor
  · intro z h
    apply IsHausdorff.haus (I := IsLocalRing.maximalIdeal ℤ_[p]) inferInstance
    intro n
    simpa only [← Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,
      PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton,sub_zero] using h n
  intro u a
  have b (m n : ℕ) (g : m ≤ n) : (p : ℤ_[p])^m ∣ u n-u m := by
    induction n, g using Nat.le_induction with
    | base => simp
    | succ n h k =>
      rw [← sub_add_sub_cancel (u (n+1)) (u n) (u m)]
      exact dvd_add (dvd_trans (pow_dvd_pow _ h) (a n)) k
  have h := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[p])
    (f := u) inferInstance
  simp only [← Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,
    PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  obtain ⟨l,hl⟩ := h (fun {m n} g => dvd_sub_comm.mp (b m n g))
  exact ⟨l,fun n => dvd_sub_comm.mp (hl n)⟩

theorem reduction : Modulus (p : ℤ_[p]) PadicInt.toZMod := by
  intro z
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem reductions (n : ℕ) : Modulus ((p : ℤ_[p])^n) (PadicInt.toZModPow n) := by
  intro z
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]

end
end EPI.Incidence
