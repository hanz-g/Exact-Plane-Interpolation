import BiranIINativeAttachingBinaryProjectiveFractions
import EPIPaperICriticalProjectiveCoordinatePowerDivisibility

/-! Global sections of the genuine native attaching projective line.
The two retained variables are exactly the labels complementary to
the deleted parameter coordinate. The proof uses actual chart
fractions, not the dimension formula for an abstract binary vector space. -/
namespace BiranII.NativeAttachingBinaryProjectiveForms
open AlgebraicGeometry CategoryTheory MvPolynomial
open BiranII.NativeAttachingBinaryProjectiveFractions
open EPIPaperI.CriticalProjectiveCoordinatePowerDivisibility
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (R : Type u) [CommRing R]

abbrev firstAttachingLabel : AttachingLabels := ⟨some (0 : Fin 2), by decide⟩
abbrev secondAttachingLabel : AttachingLabels := ⟨some (1 : Fin 2), by decide⟩

theorem actual_attaching_coordinate_opens_cover : (⨆ i : AttachingLabels, baseOpen R i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (attachingGrading R)
    (MvPolynomial.X : AttachingLabels → MvPolynomial AttachingLabels R)
    (MvPolynomial.irrelevant_eq_span_X AttachingLabels R).le

theorem actual_attaching_projective_twisting_section_surjective (D : ℕ) :
    Function.Surjective
      (Proj.toTwistingSheaf (attachingGrading R) (rfl : (D : ℤ) = D) ⊤) := by
  intro s
  choose a n h F e using fun i : AttachingLabels ↦ actualRestriction_exists_fraction R s i
  have hrel (i j : AttachingLabels) :
      (X j : MvPolynomial AttachingLabels R) ^ a j * (F i).val = X i ^ a i * (F j).val :=
    actual_section_fraction_cross_multiplication R s i j (h i) (h j) (F i) (F j) (e i) (e j)
  obtain ⟨Q, hQ⟩ := coordinate_power_dvd_other_pow_mul
    (by decide : firstAttachingLabel ≠ secondAttachingLabel)
    (a firstAttachingLabel) (a secondAttachingLabel) (F firstAttachingLabel).val
      ⟨(F secondAttachingLabel).val, hrel firstAttachingLabel secondAttachingLabel⟩
  have hFQ (i : AttachingLabels) : (F i).val = (X i : MvPolynomial AttachingLabels R) ^ a i * Q := by
    apply ((MvPolynomial.isRegular_X (n := firstAttachingLabel) (R := R)).pow (a firstAttachingLabel)).left
    beta_reduce
    rw [← hrel firstAttachingLabel i, hQ]
    ac_rfl
  have hpower (i : AttachingLabels) :
      (X i : MvPolynomial AttachingLabels R) ^ a i ∈ attachingGrading R (a i) := by
    simpa only [Nat.mul_one] using baseCoord_pow_degree R i (a i)
  have hG : (X firstAttachingLabel : MvPolynomial AttachingLabels R) ^ a firstAttachingLabel * Q
      ∈ attachingGrading R (n firstAttachingLabel) :=
    hQ ▸ (F firstAttachingLabel).property
  have hn : n firstAttachingLabel = a firstAttachingLabel + D := by
    have h0 := h firstAttachingLabel
    simp only [Nat.mul_one] at h0
    omega
  have hQform : Q = DirectSum.decompose (attachingGrading R) Q D := by
    refine ((MvPolynomial.isRegular_X (n := firstAttachingLabel) (R := R)).pow
      (a firstAttachingLabel)).left ?_
    beta_reduce
    rw [← DirectSum.decompose_of_mem_same (attachingGrading R) hG,
      DirectSum.coe_decompose_mul_of_left_mem_of_le (attachingGrading R) (hpower firstAttachingLabel) (by omega),
      show n firstAttachingLabel - a firstAttachingLabel = D by omega]
  refine ⟨⟨Q, hQform ▸ (DirectSum.decompose (attachingGrading R) Q D).property⟩,
    Proj.twistingSheaf.ext fun x ↦ ?_⟩
  rw [Proj.toTwistingSheaf_apply_apply]
  have hx : x.val ∈ ⨆ i : AttachingLabels, baseOpen R i := by
    rw [actual_attaching_coordinate_opens_cover R]
    exact x.property
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hread := Proj.twistingSheaf.res_apply
    (homOfLE (le_top (a := baseOpen R i))) s ⟨x.val, hi⟩
  change (actualRestriction R s i).val ⟨x.val, hi⟩ = s.val x at hread
  rw [e i, actualFraction] at hread
  refine (hread.symm.trans ((Proj.twistingSheaf.const_apply ..).trans
    (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)))).symm
  simp [hFQ i, mul_comm]

theorem actual_attaching_projective_twisting_section_injective (D : ℕ) :
    Function.Injective (Proj.toTwistingSheaf (attachingGrading R) (rfl : (D : ℤ) = D) ⊤) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro F hF
  have e := congrArg ((Proj.twistingSheaf (attachingGrading R) (D : ℤ)).presheaf.map
      (homOfLE (le_top (a := baseOpen R firstAttachingLabel))).op) hF
  rw [Proj.res_toTwistingSheaf, map_zero, Proj.toTwistingSheaf_eq_const,
    Proj.twistingSheaf.const_eq_zero_iff
      (HomogeneousIdeal.mem_irrelevant_of_mem (attachingGrading R) Nat.zero_lt_one
        (baseCoord_degree R firstAttachingLabel))] at e
  obtain ⟨a, ha⟩ := e
  exact Subtype.ext (((MvPolynomial.isRegular_X (n := firstAttachingLabel) (R := R)).pow a
    ).left.mul_left_eq_zero_iff.mp ha)

end
end BiranII.NativeAttachingBinaryProjectiveForms
