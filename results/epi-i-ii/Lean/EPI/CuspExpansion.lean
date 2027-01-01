import EPI.CuspCenter

/-! Expansion after translating any chosen plane point to the origin. A linear factor on the normalization which divides both pulled-back coordinates occurs to at least the full prescribed order. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

theorem centered_expand (p : K × K) (h : F.IsHomogeneous d) :
    F = ∑ u ∈ (shift p (affine F)).support,
      centered p d u ((shift p (affine F)).coeff u) := by
  apply affine_unique h
  · exact IsHomogeneous.sum _ _ _ fun u w => centered_hom _ _ _
      ((le_totalDegree w).trans ((shift_degree _ _).trans (affine_degree h)))
  apply (shift p).injective
  simp only [map_sum,centered_affine]
  exact (shift p (affine F)).as_sum

theorem minimum {u : Fin 2 →₀ ℕ} (l : f ∈ markedIdeal p ^ m)
    (h : u ∈ (shift p f).support) : m ≤ u.degree := by
  by_contra! q
  exact mem_support_iff.mp h (low l u q)

theorem branch_order (h : F.IsHomogeneous d) (l : affine F ∈ markedIdeal p ^ m)
    {y : H 2 K} (t : ∀ i, y ∣ pull x (originAt p i)) : y^m ∣ pull x F := by
  rw [centered_expand p h,map_sum]
  refine Finset.dvd_sum fun u w => ?_
  have k := minimum l w
  rw [degree_eq] at k
  simp only [centered,map_mul,map_pow]
  apply dvd_mul_of_dvd_left
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow _ k)
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (t 0) _) (pow_dvd_pow_of_dvd (t 1) _)

theorem degree_one_prime {f : R K} (h : f.totalDegree ≤ 1) (e : f ≠ 0)
    (n : ¬IsUnit f) : Prime f := by
  suffices Irreducible f from this.prime
  refine ⟨n,fun a b t => ?_⟩
  rw [t] at h e
  by_contra! k
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)] at h
  have := positive_degree (left_ne_zero_of_mul e) k.1
  have := positive_degree (right_ne_zero_of_mul e) k.2
  omega

theorem branch_prime {u : Fin 2 → K} (t : ∃ i, u i ≠ 0) : Prime (vanishAt u) := by
  apply degree_one_prime (Torsion.linear_degree u) (Torsion.linear_nonzero t)
  intro e
  exact (e.map (eval u)).ne_zero (vanish_self u)

end
end EPI.Incidence.Coble.Cusp
