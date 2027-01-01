import BiranIIPlaneLaurentFiniteDenominator
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Finite Laurent cochains of one signed degree lift to literal homogeneous
polynomial numerators over the same field. The original twisting degree is
retained even for negative weights. -/
namespace BiranII.PlaneLaurentHomogeneousFraction
open MvPolynomial Finset
open BiranII.PlaneLaurentFractionCode BiranII.PlaneLaurentFiniteDenominator
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [CommRing k]

def planeSignedDegree (e : Fin 3 → ℤ) : ℤ := e 0 + e 1 + e 2

theorem plane_fraction_exponent_has_difference_degree (m p : Fin 3 →₀ ℕ) :
    planeSignedDegree (planeFractionExponent m p) = (p.degree : ℤ) - (m.degree : ℤ) := by
  change ((p 0 : ℤ) - (m 0 : ℤ)) + ((p 1 : ℤ) - (m 1 : ℤ)) +
    ((p 2 : ℤ) - (m 2 : ℤ)) = (p.degree : ℤ) - (m.degree : ℤ)
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_three, Nat.cast_add]
  omega

theorem plane_denominator_nsmul_degree (m : Fin 3 →₀ ℕ) (N : ℕ) :
    (N • m).degree = N * m.degree := by
  simpa only [Nat.nsmul_eq_mul] using (map_nsmul (Finsupp.degree (σ := Fin 3) (R := ℕ)) N m)

theorem homogeneous_fraction_code_has_signed_degree
    {n : ℕ} (m : Fin 3 →₀ ℕ) (P : MvPolynomial (Fin 3) k) (hn : P.IsHomogeneous n)
    (e : Fin 3 → ℤ) (he : planeFractionLaurent m P e ≠ 0) :
    planeSignedDegree e = (n : ℤ) - (m.degree : ℤ) := by
  classical
  have hmem := Finsupp.mem_support_iff.mpr he
  change e ∈ (Finsupp.embDomain (planeFractionExponent m)
    (AddMonoidAlgebra.coeff P)).support at hmem
  rw [Finsupp.support_embDomain] at hmem
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hmem
  change p ∈ P.support at hp
  rw [plane_fraction_exponent_has_difference_degree]
  have hpdeg : n = p.degree := hn.degree_eq_sum_deg_support hp
  exact congrArg (fun j : ℕ => (j : ℤ) - (m.degree : ℤ)) hpdeg.symm

theorem homogeneous_laurent_is_literal_homogeneous_fraction
    (m : Fin 3 →₀ ℕ) (D : ℤ) (hm : 0 < m.degree) (F : (Fin 3 → ℤ) →₀ k)
    (hF : ∀ e ∈ F.support, ∀ i : Fin 3, m i = 0 → 0 ≤ e i)
    (hD : ∀ e ∈ F.support, planeSignedDegree e = D) :
    ∃ (N n : ℕ) (P : MvPolynomial (Fin 3) k),
      (n : ℤ) = (N * m.degree : ℕ) + D ∧ P.IsHomogeneous n ∧
      planeFractionLaurent (N • m) P = F := by
  obtain ⟨N,hN,P,hP⟩ :=
    plane_finite_laurent_exists_literal_common_denominator m F (Int.toNat (-D)) hF
  have hNmul : N ≤ N * m.degree := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left N (Nat.one_le_iff_ne_zero.mpr (ne_of_gt hm))
  have hC : 0 ≤ (N * m.degree : ℕ) + D := by
    by_cases h0 : 0 ≤ D
    · omega
    · have hi : (Int.toNat (-D) : ℤ) = -D := Int.toNat_of_nonneg (by omega)
      have hNC : (Int.toNat (-D) : ℤ) ≤ (N * m.degree : ℕ) := by
        exact_mod_cast hN.trans hNmul
      omega
  let n := Int.toNat ((N * m.degree : ℕ) + D)
  have hn : (n : ℤ) = (N * m.degree : ℕ) + D := Int.toNat_of_nonneg hC
  refine ⟨N,n,P,hn,?_,hP⟩
  intro ex he
  change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) ex = n
  rw [← Finsupp.degree_eq_weight_one]
  have hCoeff : F (planeFractionExponent (N • m) ex) ≠ 0 := by
    rw [← hP]
    change Finsupp.embDomain (planeFractionExponent (N • m))
      (AddMonoidAlgebra.coeff P) (planeFractionExponent (N • m) ex) ≠ 0
    rw [Finsupp.embDomain_apply_self]
    exact he
  have hDegree := hD _ (Finsupp.mem_support_iff.mpr hCoeff)
  rw [plane_fraction_exponent_has_difference_degree, plane_denominator_nsmul_degree] at hDegree
  omega

end
end BiranII.PlaneLaurentHomogeneousFraction
