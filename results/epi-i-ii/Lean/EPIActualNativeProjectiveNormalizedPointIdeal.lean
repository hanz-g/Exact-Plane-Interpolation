import BiranIIProjectiveCoordinateChartBasisFlexible
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! A normalized projective point has one fixed list of homogeneous
linear forms, independent of the chosen native standard chart. Their
normalized fractions cut out the actual field-evaluation ideal on a
nonvanishing chart and generate the unit ideal on a missing chart.
This is a scheme-chart algebra input to global homogeneous centre
generation, not a claim of global projectivity. -/
namespace EPI.ActualNativeProjectiveNormalizedPointIdeal
open HomogeneousLocalization MvPolynomial
open BiranII.ProjectiveCoordinateChartBasisFlexible
set_option autoImplicit false
noncomputable section
universe u w

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} {k : Type (max u w)} [Field k]
variable (a : σ → k) (l b : σ)
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "H" => (Away G (MvPolynomial.X b))
local notation "D" => (MvPolynomial {j : σ // j ≠ b} k)
local notation "r" => (TauCeti.MvPolynomial.awayXRatio (R := k) b)

/-- The same homogeneous linear form is used on every chart. -/
def nativePointLinearForm (j : σ) : MvPolynomial σ k :=
  MvPolynomial.X j - MvPolynomial.C (a j) * MvPolynomial.X l

theorem native_point_linear_form_degree_one (j : σ) :
    nativePointLinearForm a l j ∈ G 1 := by
  unfold nativePointLinearForm
  rw [← MvPolynomial.smul_eq_C_mul]
  exact (G 1).sub_mem
    ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k j))
    ((G 1).smul_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k l)))

/-- The homogeneous fraction F_j/X_b in the true chart ring. -/
def nativePointLinearFormChart (j : σ) : H :=
  MvPolynomial.aeval r (nativePointLinearForm a l j)

theorem native_point_linear_form_chart_fraction (j : σ) :
    nativePointLinearFormChart a l b j =
      Away.mk G ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k b)) 1
        (nativePointLinearForm a l j) (by simpa only [one_nsmul] using
          native_point_linear_form_degree_one a l j) := by
  exact ((mem_homogeneousSubmodule _ _).mp (native_point_linear_form_degree_one a l j)).aeval_awayXRatio b

theorem native_point_linear_form_chart_read (j : σ) :
    nativePointLinearFormChart a l b j = r j - algebraMap k H (a j) * r l := by
  unfold nativePointLinearFormChart nativePointLinearForm
  rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_X]

def nativeNormalizedPointChartFieldRead : H →ₐ[k] k :=
  (MvPolynomial.aeval (fun j : {j : σ // j ≠ b} => a j.val / a b)).comp
    (projectiveCoordinateChartBasis (k := k) b).symm.toAlgHom

theorem native_normalized_point_chart_field_read_ratio (hb : a b ≠ 0) (j : σ) :
    nativeNormalizedPointChartFieldRead a b (r j) = a j / a b := by
  classical
  by_cases h : j = b
  · subst j
    rw [TauCeti.MvPolynomial.awayXRatio_self, map_one, div_self hb]
  · let E : D ≃ₐ[k] H := projectiveCoordinateChartBasis (k := k) b
    rw [← actual_projective_coordinate_chart_basis_variable (k := k) b ⟨j,h⟩]
    change MvPolynomial.aeval (fun j : {j : σ // j ≠ b} => a j.val / a b)
      (E.symm (E (MvPolynomial.X ⟨j,h⟩))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]

theorem native_normalized_point_chart_linear_ideal_of_zero (hb : a b = 0) :
    Ideal.span (Set.range (nativePointLinearFormChart a l b)) = ⊤ := by
  have h : nativePointLinearFormChart a l b b = 1 := by
    rw [native_point_linear_form_chart_read, TauCeti.MvPolynomial.awayXRatio_self, hb,
      map_zero, zero_mul, sub_zero]
  exact Ideal.eq_top_of_isUnit_mem _ (h ▸ Ideal.subset_span ⟨b,rfl⟩) isUnit_one

theorem native_normalized_point_chart_linear_ideal_eq_ker
    (hl : a l = 1) (hb : a b ≠ 0) :
    Ideal.span (Set.range (nativePointLinearFormChart a l b)) =
      RingHom.ker (nativeNormalizedPointChartFieldRead a b).toRingHom := by
  let I : Ideal H := Ideal.span (Set.range (nativePointLinearFormChart a l b))
  let ρ : H →ₐ[k] k := nativeNormalizedPointChartFieldRead a b
  have hread (j : σ) : ρ (r j) = a j / a b :=
    native_normalized_point_chart_field_read_ratio a b hb j
  have hle : I ≤ RingHom.ker ρ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ρ (nativePointLinearFormChart a l b j) = 0
    rw [native_point_linear_form_chart_read, map_sub, map_mul, ρ.commutes, hread, hread]
    change a j / a b - a j * (a l / a b) = 0
    simp only [hl, div_eq_mul_inv, one_mul, sub_self]
  have hmem (j : σ) : r j - algebraMap k H (a j / a b) ∈ I := by
    have hmul : algebraMap k H (a j / a b) * algebraMap k H (a b) =
        algebraMap k H (a j) := by
      rw [← map_mul, div_mul_cancel₀ _ hb]
    have he : r j - algebraMap k H (a j / a b) =
        nativePointLinearFormChart a l b j -
          algebraMap k H (a j / a b) * nativePointLinearFormChart a l b b := by
      simp only [native_point_linear_form_chart_read, TauCeti.MvPolynomial.awayXRatio_self]
      rw [mul_sub, mul_one, ← mul_assoc, hmul]
      ring
    rw [he]
    exact I.sub_mem (Ideal.subset_span ⟨j,rfl⟩)
      (I.mul_mem_left _ (Ideal.subset_span ⟨b,rfl⟩))
  let q : H →ₐ[k] H ⧸ I := Ideal.Quotient.mkₐ k I
  let φ : H →ₐ[k] H ⧸ I := (Algebra.ofId k (H ⧸ I)).comp ρ
  have hq : q = φ := by
    apply AlgHom.ext_of_adjoin_eq_top (TauCeti.MvPolynomial.adjoin_range_awayXRatio (R := k) b)
    rintro _ ⟨j,rfl⟩
    change q (r j) = algebraMap k (H ⧸ I) (ρ (r j))
    rw [hread]
    have hz : q (r j - algebraMap k H (a j / a b)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hmem j)
    rw [map_sub] at hz
    exact (sub_eq_zero.mp hz).trans (q.commutes _)
  apply le_antisymm hle
  intro z hz
  have hzρ : ρ z = 0 := RingHom.mem_ker.mp hz
  have hzq : q z = 0 := by
    rw [hq]
    change algebraMap k (H ⧸ I) (ρ z) = 0
    rw [hzρ, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzq

end
end EPI.ActualNativeProjectiveNormalizedPointIdeal
