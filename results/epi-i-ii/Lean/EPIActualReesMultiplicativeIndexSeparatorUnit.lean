import BiranIIReesOverlapLocalization

/-! Exact inverse of a coefficient factor on the standard chart of a
multiplied Rees index. The inverse lives in the genuine homogeneous Rees
chart, not only in a larger ambient localization. -/
namespace BiranII
open HomogeneousLocalization
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem rees_chart_coefficient_factor_times_literal_ratio (q t : actualReesIndex I)
    (s : A) (h : q.val = s*t.val) :
    algebraMap A (actualReesChart I q) s * reesChartRatio I q t = 1 := by
  let S := Localization.Away q.val
  let e : actualReesChart I q ≃ₐ[A] I.affineBlowup q.val S :=
    reesAlgebra.awayEquivAffineBlowup S q.property.1
  let r := Away.mk (reesAlgebra.grade I) (reesAlgebra.monomialDegreeOne_mem_grade q.property.1)
    1 (actualReesMonomial I t) (by simpa only [one_nsmul] using
      reesAlgebra.monomialDegreeOne_mem_grade t.property.1)
  have hratio : reesChartRatio I q t = r := by
    unfold reesChartRatio r
    simp only [Away.isLocalizationElem, pow_one]
    rfl
  have hr : (e (reesChartRatio I q t) : S) = TauCeti.Localization.divBy t.val q.val := by
    rw [hratio]
    exact congrArg Subtype.val
      (reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne S q.property.1 t.property.1)
  have hc : e (algebraMap A (actualReesChart I q) s) = algebraMap A (I.affineBlowup q.val S) s :=
    e.commutes s
  apply e.injective
  rw [map_mul, hc, map_one]
  apply Subtype.ext
  change algebraMap A S s * (e (reesChartRatio I q t) : S) = 1
  rw [hr]
  apply (IsLocalization.Away.algebraMap_isUnit (S := S) q.val).mul_left_cancel
  calc
    algebraMap A S q.val * (algebraMap A S s * TauCeti.Localization.divBy t.val q.val) =
        algebraMap A S s * (algebraMap A S q.val * TauCeti.Localization.divBy t.val q.val) := by ac_rfl
    _ = algebraMap A S s * algebraMap A S t.val :=
      congrArg (fun z : S => algebraMap A S s * z)
        (TauCeti.Localization.algebraMap_mul_divBy (S := S) t.val q.val)
    _ = algebraMap A S q.val * 1 :=
      ((map_mul (algebraMap A S) s t.val).symm.trans (congrArg (algebraMap A S) h.symm)).trans
        (mul_one _).symm

theorem rees_chart_coefficient_factor_isUnit (q t : actualReesIndex I)
    (s : A) (h : q.val = s*t.val) :
    IsUnit (algebraMap A (actualReesChart I q) s) :=
  IsUnit.of_mul_eq_one (reesChartRatio I q t) (rees_chart_coefficient_factor_times_literal_ratio I q t s h)

end
end BiranII
