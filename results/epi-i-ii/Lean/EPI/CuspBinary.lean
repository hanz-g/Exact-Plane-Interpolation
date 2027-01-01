import EPI.CuspDivisibility

/-! Divide off both endpoints and all eighteen finite branches. The remaining binary form is homogeneous of the exact degree specified by intersection with the sextic. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

theorem homogeneous_quotient {a b : H 2 K} (h : a.IsHomogeneous m) (l : a ≠ 0)
    (q : (a*b).IsHomogeneous (m+n)) : b.IsHomogeneous n := by
  by_cases z : b = 0
  · rw [z];exact isHomogeneous_zero ..
  have t := q.totalDegree_le
  rw [totalDegree_mul_of_isDomain l z,h.totalDegree l] at t
  have u := top_mul h.totalDegree_le (by omega : b.totalDegree ≤ n)
  rw [show top (m+n) (a*b) = a*b from homogeneousComponent_eq_self q,
    show top m a = a from homogeneousComponent_eq_self h] at u
  exact (mul_left_cancel₀ l u).symm ▸ homogeneousComponent_isHomogeneous n b

theorem finite_hom (x : Point K) : (finite x).IsHomogeneous 18 := by
  rw [← product_linear]
  have h := IsHomogeneous.prod univ (linear x) (fun _ => 1) fun _ _ => linear_vanish _
  simpa [Pairs] using h

theorem finite_ne (x : Point K) : finite x ≠ 0 := fun h =>
  one_ne_zero ((endpoints_finite x).2.symm.trans (by rw [h,map_zero]))

theorem axis_divides (x : Point K) (h : F.IsHomogeneous d)
    (t : affine F ∈ sections (site x) (systemClass d m n)) :
    axis K ^ m ∣ pull x F := by
  have s := first_order t
  rw [first_site] at s
  apply branch_order h s
  intro i
  have z : ∀ i, markCoordinate ((0,0) : K × K) i = 0 := by intro j;fin_cases j <;> rfl
  fin_cases i
  · simpa [originAt,z,pull_X,map_mul] using (show axis K ∣ V x 1 from
      ⟨U x,factor_y x⟩)
  simpa [originAt,z,pull_X,map_mul] using (show axis K ∣ V x 2 from
      ⟨Image.W x,factor_z x⟩)

theorem residual_binary (e : FieldOfDefinition →+* K) (h : F.IsHomogeneous d)
    (t : affine F ∈ sections (site (point e)) (systemClass d m n))
    (z : 6*d = (2*m+18*n)+r) :
    ∃ q : H 2 K, q.IsHomogeneous r ∧
      pull (point e) F = axis K ^ m * finite (point e) ^ n * q := by
  obtain ⟨s,l⟩ := axis_divides _ h t
  obtain ⟨q,j⟩ := divide_finite e h t l
  rw [j,← mul_assoc] at l
  have a : (axis K).IsHomogeneous 2 :=
    (isHomogeneous_X K (0:Fin 2)).mul (isHomogeneous_X K 1)
  have y := pull_hom (point e) h
  rw [z,l] at y
  exact ⟨_,homogeneous_quotient ((a.pow m).mul ((finite_hom _).pow n))
    (mul_ne_zero (pow_ne_zero _ (axis_nonzero _)) (pow_ne_zero _ (finite_ne _))) y,l⟩

end
end EPI.Incidence.Coble.Cusp
