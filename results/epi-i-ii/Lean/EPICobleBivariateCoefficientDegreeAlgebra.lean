import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.BigOperators
import Lean.Elab.Tactic.Omega

/-! Degree in the base ring of the actual two-ruling polynomial
coefficients; stable under multiplication and sums. No bound is
imposed on the other variable by this lemma. -/
noncomputable section
namespace EPI.CobleBivariateCoefficientDegreeAlgebra
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u v
variable {K : Type u} [Field K]
abbrev CoeffDegreeLE (P : (K[X])[X]) (d : ℕ) : Prop :=
  ∀ k : ℕ, (P.coeff k).natDegree ≤ d

theorem coeff_degree_const (p : K[X]) (d : ℕ) (hp : p.natDegree ≤ d) :
    CoeffDegreeLE (Polynomial.C p) d := by
  intro k
  cases k with
  | zero => simpa only [Polynomial.coeff_C_zero] using hp
  | succ k => simp only [Polynomial.coeff_C_succ,Polynomial.natDegree_zero,Nat.zero_le]

theorem coeff_degree_linear (a b : K[X]) (d : ℕ) (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    CoeffDegreeLE (Polynomial.C a + Polynomial.C b*Polynomial.X) d := by
  intro k
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul_X]
  cases k with
  | zero => simpa only [Polynomial.coeff_C_zero,ite_eq_right (by decide : (0:ℕ) ≠ 1),add_zero] using ha
  | succ k =>
    rw [Polynomial.coeff_C_succ,zero_add]
    split_ifs
    · exact hb
    · simp

theorem coeff_degree_mul (P Q : (K[X])[X]) (d e : ℕ)
    (hP : CoeffDegreeLE P d) (hQ : CoeffDegreeLE Q e) :
    CoeffDegreeLE (P*Q) (d+e) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact Polynomial.natDegree_mul_le.trans (add_le_add (hP k.1) (hQ k.2))

theorem coeff_degree_pow (P : (K[X])[X]) (d : ℕ) (hP : CoeffDegreeLE P d) (n : ℕ) :
    CoeffDegreeLE (P^n) (n*d) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.zero_mul]
    simpa only [map_one] using (coeff_degree_const (1 : K[X]) 0 (by simp))
  | succ n ih =>
    simpa only [pow_succ,Nat.succ_mul] using coeff_degree_mul (P^n) P (n*d) d ih hP

theorem coeff_degree_sum {ι : Type v} (s : Finset ι) (P : ι → (K[X])[X]) (d : ℕ)
    (h : ∀ i ∈ s, CoeffDegreeLE (P i) d) :
    CoeffDegreeLE (∑ i ∈ s, P i) d := by
  intro k
  rw [Polynomial.finsetSum_coeff]
  exact Polynomial.natDegree_sum_le_of_forall_le s _ (fun i hi => h i hi k)

theorem coeff_degree_bounded_ruling_rows (h q D : ℕ) (c : Fin (h+1) → K[X])
    (hc : ∀ i, (c i).natDegree ≤ q) (a b a' b' : K[X])
    (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D)
    (ha' : a'.natDegree ≤ D) (hb' : b'.natDegree ≤ D) :
    CoeffDegreeLE (∑ i : Fin (h+1), Polynomial.C (c i)*
      (Polynomial.C a+Polynomial.C b*Polynomial.X)^i.val*
      (Polynomial.C a'+Polynomial.C b'*Polynomial.X)^(h-i.val)) (q+D*h) := by
  apply coeff_degree_sum
  intro i _
  have h₀ := coeff_degree_const (c i) q (hc i)
  have h₁ := coeff_degree_pow _ D (coeff_degree_linear a b D ha hb) i.val
  have h₂ := coeff_degree_pow _ D (coeff_degree_linear a' b' D ha' hb') (h-i.val)
  have hI : i.val ≤ h := Nat.lt_succ_iff.mp i.isLt
  have he : q+i.val*D+(h-i.val)*D = q+D*h := by
    have hAdd : i.val+(h-i.val) = h := by omega
    rw [Nat.add_assoc,← Nat.add_mul,hAdd,Nat.mul_comm h D]
  exact he ▸ coeff_degree_mul _ _ _ _ (coeff_degree_mul _ _ _ _ h₀ h₁) h₂

end EPI.CobleBivariateCoefficientDegreeAlgebra
