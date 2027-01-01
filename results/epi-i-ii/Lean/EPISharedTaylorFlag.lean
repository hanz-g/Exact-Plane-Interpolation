import EPISharedWeightedDeterminant
import EPISharedBinomialFlag

/-! The Wronskian is written with Hasse derivatives. Its determinant
has an explicit degree in any characteristic where the column degrees
are distinct in the ground field. -/

namespace EPIShared.BinaryFlag
noncomputable section
open Matrix Polynomial
set_option autoImplicit false
variable {K : Type*} [Field K] {u v n : ℕ}

theorem peak_jet (p : K[X]) (s a : ℕ) :
    peak (X ^ (s+a) * hasseDeriv s p) (p.natDegree + a)
      (p.leadingCoeff * (p.natDegree.choose s : K)) := by
  unfold peak
  by_cases h : p.natDegree < s
  · rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ h, Nat.choose_eq_zero_of_lt h]
    simp
  have l := natDegree_hasseDeriv_le p s
  constructor
  · apply (natDegree_mul_le).trans
    rw [natDegree_X_pow]
    omega
  · rw [coeff_X_pow_mul', ite_eq_left (by omega),
      hasseDeriv_coeff, show p.natDegree + a - (s + a) + s = p.natDegree by omega,
      coeff_natDegree, mul_comm]

theorem below_jet (p : K[X]) {s a w : ℕ} (lt : w < s+a) :
    peak (X ^ w * hasseDeriv s p) (p.natDegree + a) 0 := by
  unfold peak
  by_cases h : p.natDegree < s
  · rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ h]
    simp
  have l := natDegree_hasseDeriv_le p s
  have e : (X ^ w * hasseDeriv s p).natDegree < p.natDegree+a := by
    apply (natDegree_mul_le).trans_lt
    rw [natDegree_X_pow]
    omega
  exact ⟨e.le, coeff_eq_zero_of_natDegree_lt e⟩

def topFlag (p : Fin n → K[X]) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (p j).leadingCoeff * ((p j).natDegree.choose i.val : K)

theorem topFlag_det (p : Fin n → K[X]) (nz : ∀ i, p i ≠ 0)
    (hd : Function.Injective fun i => ((p i).natDegree : K)) :
    (topFlag p).det ≠ 0 := by
  change (Matrix.of fun i j => (p j).leadingCoeff *
    flag K (fun j => (p j).natDegree) i j).det ≠ 0
  rw [det_mul_row (fun j => (p j).leadingCoeff) (flag K (fun j => (p j).natDegree))]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => leadingCoeff_ne_zero.mpr (nz i))
    (flag_det _ hd)

def wronskian (p : Fin n → K[X]) : Matrix (Fin n) (Fin n) K[X] :=
  Matrix.of fun i j => hasseDeriv i.val (p j)

theorem wronskian_degree (p : Fin n → K[X]) (nz : ∀ i, p i ≠ 0)
    (hd : Function.Injective fun i => ((p i).natDegree : K)) :
    (wronskian p).det ≠ 0 ∧
    (∑ i : Fin n, i.val) + (wronskian p).det.natDegree = ∑ j, (p j).natDegree ∧
    (wronskian p).det.leadingCoeff = (topFlag p).det :=
  weighted_det (wronskian p) Fin.val (fun j => (p j).natDegree)
    (topFlag p) (fun i j => peak_jet (p j) i.val 0) (topFlag_det p nz hd)

end
end EPIShared.BinaryFlag
