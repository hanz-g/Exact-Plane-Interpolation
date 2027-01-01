import EPIPaperISexticLiteralChartCore

/-! The actual overlap of two source charts from the original sextic series.
Its two projections are precisely the existing homogeneous restrictions,
and both normalized ratios are read in the one literal product denominator. -/
noncomputable section

namespace EPIPaperISexticProj
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (S : Type u) [CommRing S]

abbrev literalFormPairDen (i j : Fin 3) : Poly S := forms S i * forms S j

abbrev LiteralFormPairChart (i j : Fin 3) := Away (grade S) (literalFormPairDen S i j)

theorem literalFormPairDen_grade (i j : Fin 3) :
    literalFormPairDen S i j ∈ grade S (6+6) :=
  SetLike.mul_mem_graded (forms_grade S i) (forms_grade S j)

def literalSourceOverlapLeft (i j : Fin 3) : FormChart S i →+* LiteralFormPairChart S i j :=
  awayMap (grade S) (forms_grade S j)
    (show literalFormPairDen S i j = forms S i * forms S j from rfl)

def literalSourceOverlapRight (i j : Fin 3) : FormChart S j →+* LiteralFormPairChart S i j :=
  awayMap (grade S) (forms_grade S i)
    (show literalFormPairDen S i j = forms S j * forms S i from mul_comm _ _)

def literalSourceOverlapIso (i j : Fin 3) :
    pullback (literalSourceChartInclusion S i) (literalSourceChartInclusion S j) ≅
      Spec (CommRingCat.of (LiteralFormPairChart S i j)) :=
  Proj.pullbackAwayιIso (grade S) (forms_grade S i) (by decide : 0 < (6 : ℕ))
    (forms_grade S j) (by decide : 0 < (6 : ℕ))
    (show literalFormPairDen S i j = forms S i * forms S j from rfl)

theorem literalSourceOverlapIso_inv_fst (i j : Fin 3) :
    (literalSourceOverlapIso S i j).inv ≫
        pullback.fst (literalSourceChartInclusion S i) (literalSourceChartInclusion S j) =
      Spec.map (CommRingCat.ofHom (literalSourceOverlapLeft S i j)) :=
  Proj.pullbackAwayιIso_inv_fst (grade S) (forms_grade S i) (by decide : 0 < (6 : ℕ))
    (forms_grade S j) (by decide : 0 < (6 : ℕ))
    (show literalFormPairDen S i j = forms S i * forms S j from rfl)

theorem literalSourceOverlapIso_inv_snd (i j : Fin 3) :
    (literalSourceOverlapIso S i j).inv ≫
        pullback.snd (literalSourceChartInclusion S i) (literalSourceChartInclusion S j) =
      Spec.map (CommRingCat.ofHom (literalSourceOverlapRight S i j)) :=
  Proj.pullbackAwayιIso_inv_snd (grade S) (forms_grade S i) (by decide : 0 < (6 : ℕ))
    (forms_grade S j) (by decide : 0 < (6 : ℕ))
    (show literalFormPairDen S i j = forms S i * forms S j from rfl)

theorem literalSourceOverlapLeft_ratio_value (i j k : Fin 3) :
    (literalSourceOverlapLeft S i j (formRatio S i k)).val =
      Localization.mk (forms S k * forms S j)
        (⟨literalFormPairDen S i j, ⟨1, pow_one _⟩⟩ : Submonoid.powers (literalFormPairDen S i j)) := by
  simp only [literalSourceOverlapLeft, formRatio, HomogeneousLocalization.awayMap_mk, Away.val_mk,
    pow_one]

theorem literalSourceOverlapRight_ratio_value (i j k : Fin 3) :
    (literalSourceOverlapRight S i j (formRatio S j k)).val =
      Localization.mk (forms S k * forms S i)
        (⟨literalFormPairDen S i j, ⟨1, pow_one _⟩⟩ : Submonoid.powers (literalFormPairDen S i j)) := by
  simp only [literalSourceOverlapRight, formRatio, HomogeneousLocalization.awayMap_mk, Away.val_mk,
    pow_one]

/-- The original projective coordinate transition on the actual scheme overlap,
with orientation (f_k/f_i)(f_i/f_j)=f_k/f_j. -/
theorem literalSourceOverlap_ratio_transition (i j k : Fin 3) :
    literalSourceOverlapLeft S i j (formRatio S i k) *
        literalSourceOverlapRight S i j (formRatio S j i) =
      literalSourceOverlapRight S i j (formRatio S j k) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, literalSourceOverlapLeft_ratio_value,
    literalSourceOverlapRight_ratio_value, literalSourceOverlapRight_ratio_value,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  change (forms S i * forms S j) * ((forms S k * forms S j) * (forms S i * forms S i)) =
    ((forms S i * forms S j) * (forms S i * forms S j)) * (forms S k * forms S i)
  ring

end EPIPaperISexticProj
