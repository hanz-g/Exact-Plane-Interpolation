import BiranIIReesOverlapLocalization

namespace BiranII
open HomogeneousLocalization
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

/-- A numerator in the original centre need not itself be a nonzero
chart index to have an exact degree-one fraction on this chart. -/
def reesChartDegreeOneNumeratorRatio (q : actualReesIndex I) (b : A) (hb : b ∈ I) :
    actualReesChart I q :=
  Away.mk (reesAlgebra.grade I) (reesAlgebra.monomialDegreeOne_mem_grade q.property.1) 1
    (reesAlgebra.monomialDegreeOne hb)
    (by simpa only [one_nsmul] using reesAlgebra.monomialDegreeOne_mem_grade hb)

theorem rees_chart_denominator_times_numerator_ratio (q : actualReesIndex I) (b : A) (hb : b ∈ I) :
    algebraMap A (actualReesChart I q) q.val * reesChartDegreeOneNumeratorRatio I q b hb =
      algebraMap A (actualReesChart I q) b := by
  let S := Localization.Away q.val
  let e : actualReesChart I q ≃ₐ[A] I.affineBlowup q.val S :=
    reesAlgebra.awayEquivAffineBlowup S q.property.1
  have hc (a : A) : e (algebraMap A (actualReesChart I q) a) =
      algebraMap A (I.affineBlowup q.val S) a := e.commutes a
  have hr : (e (reesChartDegreeOneNumeratorRatio I q b hb) : S) = TauCeti.Localization.divBy b q.val :=
    congrArg Subtype.val
      (reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne S q.property.1 hb)
  apply e.injective
  rw [map_mul, hc, hc]
  apply Subtype.ext
  change algebraMap A S q.val * (e (reesChartDegreeOneNumeratorRatio I q b hb) : S) =
    algebraMap A S b
  rw [hr]
  exact TauCeti.Localization.algebraMap_mul_divBy (S := S) b q.val

end
end BiranII
