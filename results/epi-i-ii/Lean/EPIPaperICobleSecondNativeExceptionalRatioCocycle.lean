import EPIPaperICobleSecondNativeExceptionalConormalPowerScale

/-! Comparing two generators in the same native Rees intersection:
the third homogeneous ratio gives the cocycle there, and on the
literal exceptional quotient a common conormal scalar cancels.
No new model for the overlap ring is introduced. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open BiranII HomogeneousLocalization
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s z : actualReesIndex I)

local notation "G" => reesAlgebra.grade I
local notation "m" w:arg => actualReesMonomial I w

theorem cobleSecondNativeOverlap_three_ratio_cocycle :
    reesOverlapLeftRing I t s (reesChartRatio I t s) *
      cobleSecondNativeOverlapRight I t s (reesChartRatio I s z) =
      reesOverlapLeftRing I t s (reesChartRatio I t z) := by
  let f := m t
  let g := m s
  let h := m z
  let d := f*g
  let L := Localization (Submonoid.powers d)
  have hf : f∈G 1 := reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  have hg : g∈G 1 := reesAlgebra.monomialDegreeOne_mem_grade s.property.1
  have hh : h∈G 1 := reesAlgebra.monomialDegreeOne_mem_grade z.property.1
  have htg : reesChartRatio I t s = Away.mk G hf 1 g (by simpa only [one_nsmul] using hg) := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers f)
    simp only [reesChartRatio, Away.isLocalizationElem, pow_one]
    rfl
  have hth : reesChartRatio I t z = Away.mk G hf 1 h (by simpa only [one_nsmul] using hh) := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers f)
    simp only [reesChartRatio, Away.isLocalizationElem, pow_one]
    rfl
  have hgh : reesChartRatio I s z = Away.mk G hg 1 h (by simpa only [one_nsmul] using hh) := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers g)
    simp only [reesChartRatio, Away.isLocalizationElem, pow_one]
    rfl
  have hL : (reesOverlapLeftRing I t s (reesChartRatio I t s)).val =
      (TauCeti.Localization.divBy (g*g) d : L) := by
    change (awayMap G hg (show d = f*g from rfl) (reesChartRatio I t s)).val = _
    simp only [htg,awayMap_mk,Away.val_mk,pow_one,TauCeti.Localization.divBy_def,
      Localization.mk_eq_mk'_apply]
    rfl
  have hR : (cobleSecondNativeOverlapRight I t s (reesChartRatio I s z)).val =
      (TauCeti.Localization.divBy (h*f) d : L) := by
    change (awayMap G hf (show d = g*f from mul_comm f g) (reesChartRatio I s z)).val = _
    simp only [hgh,awayMap_mk,Away.val_mk,pow_one,TauCeti.Localization.divBy_def,
      Localization.mk_eq_mk'_apply]
    rfl
  have hH : (reesOverlapLeftRing I t s (reesChartRatio I t z)).val =
      (TauCeti.Localization.divBy (h*g) d : L) := by
    change (awayMap G hg (show d = f*g from rfl) (reesChartRatio I t z)).val = _
    simp only [hth,awayMap_mk,Away.val_mk,pow_one,TauCeti.Localization.divBy_def,
      Localization.mk_eq_mk'_apply]
    rfl
  apply HomogeneousLocalization.val_injective (Submonoid.powers d)
  rw [val_mul,hL,hR,hH]
  exact ((TauCeti.Localization.divBy_mul_divBy_of_eq_mul
    (S := L) d (show d = f*g from rfl) g h).symm).trans
    (congrArg (fun w => (TauCeti.Localization.divBy w d : L)) (mul_comm g h))

theorem cobleSecondNativeExceptionalOverlap_three_ratio_cocycle :
    nativeExceptionalOverlapRatio I t s *
      nativeExceptionalOverlapRight I t s (nativeExceptionalChartQuotient I s (reesChartRatio I s z)) =
      nativeExceptionalOverlapLeft I t s (nativeExceptionalChartQuotient I t (reesChartRatio I t z)) := by
  let q := Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)
  have hL (a : actualReesChart I t) :
      q (reesOverlapLeftRing I t s a) =
        nativeExceptionalOverlapLeft I t s (nativeExceptionalChartQuotient I t a) := by
    unfold nativeExceptionalOverlapLeft nativeExceptionalChartQuotient
    rw [Ideal.quotientMap_mk]
  have hR (a : actualReesChart I s) :
      q (cobleSecondNativeOverlapRight I t s a) =
        nativeExceptionalOverlapRight I t s (nativeExceptionalChartQuotient I s a) := by
    unfold nativeExceptionalOverlapRight nativeExceptionalChartQuotient
    rw [Ideal.quotientMap_mk]
  change q (reesOverlapLeftRing I t s (reesChartRatio I t s)) * _ = _
  calc
    _ = q (reesOverlapLeftRing I t s (reesChartRatio I t s))*
        q (cobleSecondNativeOverlapRight I t s (reesChartRatio I s z)) :=
          congrArg (fun w => q (reesOverlapLeftRing I t s (reesChartRatio I t s))*w) (hR _).symm
    _ = q (reesOverlapLeftRing I t s (reesChartRatio I t s)*
        cobleSecondNativeOverlapRight I t s (reesChartRatio I s z)) := (map_mul q _ _).symm
    _ = q (reesOverlapLeftRing I t s (reesChartRatio I t z)) :=
      congrArg q (cobleSecondNativeOverlap_three_ratio_cocycle I t s z)
    _ = _ := hL _

theorem cobleSecondNativeExceptionalOverlap_ratio_unchanged_by_two_row_common_scale
    (z' : actualReesIndex I) (a : A)
    (hs : s.val-a*t.val∈I^2) (hz : z'.val-a*z.val∈I^2) :
    nativeExceptionalOverlapRight I t s (nativeExceptionalChartQuotient I s (reesChartRatio I s z')) =
      nativeExceptionalOverlapLeft I t s (nativeExceptionalChartQuotient I t (reesChartRatio I t z)) := by
  let L := nativeExceptionalOverlapLeft I t s
  let a' := nativeExceptionalOverviewCoefficient I t s a
  let b := nativeExceptionalOverlapRatio I t s
  have hb : b=a' := nativeExceptionalOverlap_ratio_eq_of_conormal_scale I t s a hs
  have hz₀ : z'.val-(a*z.val+0*t.val)∈I^2 := by simpa only [zero_mul,add_zero] using hz
  have h := nativeExceptional_ratio_changes_by_conormal_affine_transition I t z z' a 0 hz₀
  simp only [map_zero,add_zero] at h
  have h' : L (nativeExceptionalChartQuotient I t (reesChartRatio I t z')) =
      a' * L (nativeExceptionalChartQuotient I t (reesChartRatio I t z)) :=
    (congrArg L h).trans (map_mul L _ _)
  have huu : IsUnit b := by
    let π := Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)
    have hp : b*π (cobleSecondNativeOverlapRight I t s (reesChartRatio I s t))=1 :=
      (map_mul π _ _).symm.trans ((congrArg π (cobleSecondNativeOverlap_ratios_mul I t s)).trans (map_one π))
    exact isUnit_iff_exists_inv.mpr ⟨π (cobleSecondNativeOverlapRight I t s (reesChartRatio I s t)),hp⟩
  apply huu.mul_left_cancel
  exact (cobleSecondNativeExceptionalOverlap_three_ratio_cocycle I t s z').trans
    (h'.trans (congrArg (fun c => c * L (nativeExceptionalChartQuotient I t (reesChartRatio I t z))) hb.symm))

end EPIPaperI.CobleSecondBlowupChart
