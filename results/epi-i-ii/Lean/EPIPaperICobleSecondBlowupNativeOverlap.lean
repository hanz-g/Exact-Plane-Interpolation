import BiranIIReesTwoGeneratorChart

/-! Native transition of the two charts of the actual second Rees algebra.
The overlap is the existing degree-zero localization at the product of the
two degree-one monomials. No replacement chart or abstract gluing datum. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII HomogeneousLocalization
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t v : actualReesIndex I)

local notation "G" => reesAlgebra.grade I
local notation "m" w:arg => actualReesMonomial I w

/-- Right restriction into the same native target as the left restriction. -/
def cobleSecondNativeOverlapRight : actualReesChart I v →+* reesOverlap I t v :=
  awayMap G (reesAlgebra.monomialDegreeOne_mem_grade t.property.1)
    (mul_comm (m t) (m v))

theorem cobleSecondNativeChart_ratio_relation :
    algebraMap A (actualReesChart I t) t.val * reesChartRatio I t v =
      algebraMap A (actualReesChart I t) v.val := by
  let B := I.affineBlowup t.val (Localization.Away t.val)
  let e := reesActualChartToAffineBlowup I t
  let q : actualReesChart I t →ₐ[A] Localization.Away t.val := B.val.comp e.toAlgHom
  have hq : Function.Injective q := Subtype.val_injective.comp e.injective
  have hv : q (reesChartRatio I t v) = TauCeti.Localization.divBy v.val t.val :=
    reesActualChart_ratio_value I t v
  apply hq
  simp only [map_mul, q.commutes, hv]
  exact TauCeti.Localization.algebraMap_mul_divBy (S := Localization.Away t.val) v.val t.val

theorem cobleSecondNativeOverlap_right_coeff (a : A) :
    cobleSecondNativeOverlapRight I t v (algebraMap A (actualReesChart I v) a) =
      @algebraMap A (Away G (m t * m v)) _ _
        (HomogeneousLocalization.algebra (R := A) G (Submonoid.powers (m t * m v))) a := by
  exact HomogeneousLocalization.awayMap_algebraMap (R := A)
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (mul_comm (m t) (m v)) a

/-- The two affine fiber coordinates become reciprocal in the actual common
Rees open. The normalization of the common denominator is not chosen anew. -/
theorem cobleSecondNativeOverlap_ratios_mul :
    reesOverlapLeftRing I t v (reesChartRatio I t v) *
      cobleSecondNativeOverlapRight I t v (reesChartRatio I v t) = 1 := by
  let f := m t
  let g := m v
  let d := f * g
  let L := Localization (Submonoid.powers d)
  have hf : f ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  have hg : g ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade v.property.1
  have ht : reesChartRatio I t v = Away.mk G hf 1 g (by simpa only [one_nsmul] using hg) := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers f)
    simp only [reesChartRatio, Away.isLocalizationElem, pow_one]
    rfl
  have hv : reesChartRatio I v t = Away.mk G hg 1 f (by simpa only [one_nsmul] using hf) := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers g)
    simp only [reesChartRatio, Away.isLocalizationElem, pow_one]
    rfl
  have hl : (reesOverlapLeftRing I t v (reesChartRatio I t v)).val =
      (TauCeti.Localization.divBy (g * g) d : L) := by
    change (awayMap G hg (show d = f * g from rfl) (reesChartRatio I t v)).val = _
    simp only [ht, awayMap_mk, Away.val_mk, pow_one, TauCeti.Localization.divBy_def,
      Localization.mk_eq_mk'_apply]
    rfl
  have hr : (cobleSecondNativeOverlapRight I t v (reesChartRatio I v t)).val =
      (TauCeti.Localization.divBy (f * f) d : L) := by
    change (awayMap G hf (show d = g * f from mul_comm f g) (reesChartRatio I v t)).val = _
    simp only [hv, awayMap_mk, Away.val_mk, pow_one, TauCeti.Localization.divBy_def,
      Localization.mk_eq_mk'_apply]
    rfl
  apply HomogeneousLocalization.val_injective (Submonoid.powers d)
  rw [val_mul, val_one, hl, hr]
  calc
    _ = (TauCeti.Localization.divBy (g * f) d : L) :=
      (TauCeti.Localization.divBy_mul_divBy_of_eq_mul
        (S := L) d (show d = f * g from rfl) g f).symm
    _ = (TauCeti.Localization.divBy d d : L) :=
      congrArg (fun c => (TauCeti.Localization.divBy c d : L)) (mul_comm g f)
    _ = 1 := TauCeti.Localization.divBy_self d

end EPIPaperI.CobleSecondBlowupChart
