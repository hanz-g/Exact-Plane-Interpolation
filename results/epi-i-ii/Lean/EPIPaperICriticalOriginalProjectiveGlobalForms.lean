import EPIPaperICriticalProjectiveGlobalSectionOverlap
import EPIPaperICriticalProjectiveCoordinatePowerDivisibility

/-! Global sections of the actual polynomial projective twisting sheaf,
over the original ambient coefficient ring, including its nonreduced
quotients. Direct fraction descent on the three genuine coordinate
opens, without changing to SymmetricAlgebra or importing tensor APIs. -/
namespace EPIPaperI.CriticalOriginalProjectiveGlobalForms
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalProjectiveCoordinatePowerDivisibility
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (R : Type u) [CommRing R]

theorem original_coordinate_opens_cover : (⨆ i : Fin 3, baseOpen R i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (planeGrading R) (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) R)
    (MvPolynomial.irrelevant_eq_span_X (Fin 3) R).le

theorem original_projective_twisting_section_surjective (D : ℕ) :
    Function.Surjective
      (Proj.toTwistingSheaf (planeGrading R) (rfl : (D : ℤ) = D) ⊤) := by
  intro s
  choose a n h F e using fun i : Fin 3 ↦ actualRestriction_exists_fraction R s i
  have hrel (i j : Fin 3) :
      (X j : MvPolynomial (Fin 3) R) ^ a j * (F i).val = X i ^ a i * (F j).val :=
    actual_section_fraction_cross_multiplication R s i j (h i) (h j) (F i) (F j) (e i) (e j)
  obtain ⟨Q, hQ⟩ := coordinate_power_dvd_other_pow_mul (by decide : (0 : Fin 3) ≠ 1)
    (a 0) (a 1) (F 0).val ⟨(F 1).val, hrel 0 1⟩
  have hFQ (i : Fin 3) : (F i).val = (X i : MvPolynomial (Fin 3) R) ^ a i * Q := by
    apply ((MvPolynomial.isRegular_X (n := (0 : Fin 3)) (R := R)).pow (a 0)).left
    beta_reduce
    rw [← hrel 0 i, hQ]
    ac_rfl
  have hpower (i : Fin 3) :
      (X i : MvPolynomial (Fin 3) R) ^ a i ∈ planeGrading R (a i) := by
    simpa only [Nat.mul_one] using baseCoord_pow_degree R i (a i)
  have hG : (X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ a 0 * Q ∈ planeGrading R (n 0) :=
    hQ ▸ (F 0).property
  have hn : n 0 = a 0 + D := by
    have h0 := h 0
    simp only [Nat.mul_one] at h0
    omega
  have hQform : Q = DirectSum.decompose (planeGrading R) Q D := by
    refine ((MvPolynomial.isRegular_X (n := (0 : Fin 3)) (R := R)).pow (a 0)).left ?_
    beta_reduce
    rw [← DirectSum.decompose_of_mem_same (planeGrading R) hG,
      DirectSum.coe_decompose_mul_of_left_mem_of_le (planeGrading R) (hpower 0) (by omega),
      show n 0 - a 0 = D by omega]
  refine ⟨⟨Q, hQform ▸ (DirectSum.decompose (planeGrading R) Q D).property⟩,
    Proj.twistingSheaf.ext fun x ↦ ?_⟩
  rw [Proj.toTwistingSheaf_apply_apply]
  have hx : x.val ∈ ⨆ i : Fin 3, baseOpen R i := by
    rw [original_coordinate_opens_cover R]
    exact x.property
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hread := Proj.twistingSheaf.res_apply
    (homOfLE (le_top (a := baseOpen R i))) s ⟨x.val, hi⟩
  change (actualRestriction R s i).val ⟨x.val, hi⟩ = s.val x at hread
  rw [e i, actualFraction] at hread
  refine (hread.symm.trans ((Proj.twistingSheaf.const_apply ..).trans
    (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)))).symm
  simp [hFQ i, mul_comm]

end
end EPIPaperI.CriticalOriginalProjectiveGlobalForms
