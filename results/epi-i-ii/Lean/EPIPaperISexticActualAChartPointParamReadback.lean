import EPIPaperISexticActualAChartXZPolynomialGerm

/-! The actual normalization A point [a:1] via the homogeneous evaluation paramAtA; no B
semilocal ring and no replacement for aSpecRead. -/
noncomputable section

open AlgebraicGeometry HomogeneousLocalization
open scoped Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

private theorem paramAtA_ZChart_read (a : K) (ha : IsUnit a) :
    (paramAtA (RingHom.id K) ha).comp (zToA K) =
      Away.lift (grade K) (paramPolynomial (RingHom.id K) a)
        ((param_Z (RingHom.id K) a).symm ▸ isUnit_one) := by
  let φ := paramPolynomial (RingHom.id K) a
  have hz : IsUnit (φ (coordZ K)) := (param_Z (RingHom.id K) a).symm ▸ isUnit_one
  exact Away.lift_comp_awayMap (𝒜 := grade K) φ (zOther_grade K) (A_factored K)
    (unitA (RingHom.id K) ha) hz

/-- Homogeneous evaluation on the actual A chart sends its literal X/Z
parameter to a, for the original source coordinates [a:1]. -/
theorem actualAChartParamAtA_XZ (a : K) (ha : IsUnit a) :
    paramAtA (RingHom.id K) ha (aChartT K) = a := by
  let φ := paramPolynomial (RingHom.id K) a
  have hz : IsUnit (φ (coordZ K)) := (param_Z (RingHom.id K) a).symm ▸ isUnit_one
  have hx : coordX K ∈ grade K (1 • (1 : ℕ)) := by
    rw [one_nsmul]
    exact (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K 0)
  have hRatio : zCoord K = Away.mk (grade K) (coordZ_grade K) 1 (coordX K) hx :=
    EPIPaperISexticChartNorm.awayXRatio_def (R := K) (1 : Fin 2) (0 : Fin 2)
  have hread : Away.lift (grade K) φ hz (zCoord K) = a := by
    have hm := away_ratio_mul (grade K) φ hz (coordZ_grade K) hx
    rw [← hRatio] at hm
    change Away.lift (grade K) φ hz (zCoord K) *
      paramPolynomial (RingHom.id K) a (coordZ K) =
      paramPolynomial (RingHom.id K) a (coordX K) at hm
    rw [param_Z, param_X, mul_one] at hm
    exact hm
  change ((paramAtA (RingHom.id K) ha).comp (zToA K)) (zCoord K) = a
  exact (RingHom.congr_fun (paramAtA_ZChart_read K a ha) (zCoord K)).trans hread

/-- The same actual ring map, with the original K-algebra structure. -/
def actualAChartPointAt (a : K) (ha : IsUnit a) : SrcA K →ₐ[K] K where
  __ := paramAtA (RingHom.id K) ha
  commutes' c := by
    change Away.lift (grade K) (paramPolynomial (RingHom.id K) a)
      (unitA (RingHom.id K) ha)
      (algebraMap (grade K 0) (SrcA K) (algebraMap K (grade K 0) c)) = c
    rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
    exact MvPolynomial.eval₂Hom_C _ _ _

theorem actualAChartPointAt_polynomial (a : K) (ha : IsUnit a) :
    (actualAChartPointAt K a ha).comp (actualAChartXZPolynomial K) =
      Polynomial.aeval a :=
  actualAChartXZPolynomial_at_parameter K (actualAChartPointAt K a ha) a
    (actualAChartParamAtA_XZ K a ha)

/-- Any separately identified original marked field-valued A point with
that exact parameter is this actual Spec point. This avoids choosing an
isomorphism of residue fields in place of comparing the two arrows. -/
theorem actualAChartPointAt_Spec_of_read
    (a : K) (ha : IsUnit a) (e : SrcA K →ₐ[K] K) (he : e (aChartT K) = a) :
    Spec.map (CommRingCat.ofHom e.toRingHom) =
      Spec.map (CommRingCat.ofHom (paramAtA (RingHom.id K) ha)) :=
  actualAChartXZ_same_parameter_Spec K e (actualAChartPointAt K a ha)
    (he.trans (actualAChartParamAtA_XZ K a ha).symm)

end EPIPaperISexticProj
