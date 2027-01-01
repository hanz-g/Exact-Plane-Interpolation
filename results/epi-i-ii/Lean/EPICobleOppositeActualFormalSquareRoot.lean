import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Construct the actual completed root ψ with ψ²=a²+ζ and ψ(0)=a.
The coefficient recurrence uses only strictly lower coefficients and
division by 2a, with no external Henselian or completion assumption. -/
noncomputable section
namespace EPI.CobleOppositeActualFormalSquareRoot
open scoped BigOperators
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] [CharZero K]

private def rootCoeff (a : K) : ℕ → K
  | 0 => a
  | n+1 => ((if n = 0 then 1 else 0) -
      ∑ i : Fin n, rootCoeff a (i.val+1) * rootCoeff a (n-i.val)) / (2*a)
termination_by n => n
decreasing_by all_goals have hi := i.isLt; omega

omit [CharZero K] in
private theorem rootCoeff_zero (a : K) : rootCoeff a 0 = a := by rw [rootCoeff]

omit [CharZero K] in
private theorem rootCoeff_succ (a : K) (n : ℕ) :
    rootCoeff a (n+1) = ((if n=0 then 1 else 0) -
      ∑ i : Fin n, rootCoeff a (i.val+1) * rootCoeff a (n-i.val)) / (2*a) := by
  rw [rootCoeff]

omit [CharZero K] in
private theorem convolution_endpoints (c : ℕ → K) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal (n+1), c p.1 * c p.2) =
      c 0*c (n+1) + c (n+1)*c 0 + ∑ i : Fin n, c (i.val+1)*c (n-i.val) := by
  let f := fun j : ℕ => c j*c (n+1-j)
  have h₀ : (∑ p ∈ Finset.antidiagonal (n+1), c p.1*c p.2) =
      ∑ j ∈ Finset.range (n+1+1), f j :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => c i*c j) (n+1)
  have hk (j : ℕ) : f (j+1) = c (j+1)*c (n-j) := by
    unfold f
    rw [show n+1-(j+1) = n-j by omega]
  have hFin : (∑ i : Fin n, c (i.val+1)*c (n-i.val)) =
      ∑ j ∈ Finset.range n, c (j+1)*c (n-j) :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => c (j+1)*c (n-j)) n
  rw [h₀,Finset.sum_range_succ' f (n+1),
    Finset.sum_range_succ (fun j : ℕ => f (j+1)) n,hFin]
  simp only [hk]
  change (∑ j ∈ Finset.range n, c (j+1)*c (n-j)) + c (n+1)*c (n-n) + c 0*c (n+1-0) = _
  rw [Nat.sub_self,Nat.sub_zero]
  ring

def formalRoot (a : K) : PowerSeries K := PowerSeries.mk (rootCoeff a)

omit [CharZero K] in
theorem formalRoot_constant (a : K) : PowerSeries.constantCoeff (formalRoot a) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (PowerSeries.coeff_mk _ _).trans (rootCoeff_zero a)

omit [CharZero K] in
theorem formalRoot_linear (a : K) : PowerSeries.coeff 1 (formalRoot a) = (2*a)⁻¹ := by
  change PowerSeries.coeff (0+1) (PowerSeries.mk (rootCoeff a)) = _
  rw [PowerSeries.coeff_mk,rootCoeff_succ]
  simp

theorem formalRoot_square (a : K) (ha : a ≠ 0) :
    (formalRoot a)^2 = PowerSeries.C (a^2)+PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,formalRoot_constant,map_add,
      PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,add_zero]
  | succ n =>
    rw [pow_two,PowerSeries.coeff_mul]
    simp only [formalRoot,PowerSeries.coeff_mk]
    rw [convolution_endpoints,rootCoeff_zero]
    let T := ∑ i : Fin n, rootCoeff a (i.val+1)*rootCoeff a (n-i.val)
    let ε : K := if n=0 then 1 else 0
    have hs : rootCoeff a (n+1) = (ε-T) / (2*a) := rootCoeff_succ a n
    have he : PowerSeries.coeff (n+1) (PowerSeries.C (a^2)+PowerSeries.X) = ε := by
      rw [map_add,PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n),zero_add,PowerSeries.coeff_X]
      have hn : n+1=1 ↔ n=0 := by omega
      simp only [hn,ε]
    have hz : (2 : K)*a ≠ 0 := mul_ne_zero (by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)) ha
    rw [hs,he]
    change a*((ε-T)/(2*a)) + ((ε-T)/(2*a))*a + T = ε
    calc
      _ = ((ε-T)/(2*a))*(2*a) + T := by ring
      _ = ε := by rw [div_mul_cancel₀ _ hz,sub_add_cancel]

end EPI.CobleOppositeActualFormalSquareRoot
