import BiranIIReesTwistChartSections
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! The overlap of two Rees principal charts is the localization at the degree-one ratio. This identifies the scheme preimage. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t v : actualReesIndex I)

abbrev reesOverlap (t v : actualReesIndex I) :=
  Away (ReesG I) (actualReesMonomial I t * actualReesMonomial I v)

def reesChartRatio : actualReesChart I t :=
  Away.isLocalizationElem (reesAlgebra.monomialDegreeOne_mem_grade t.property.1)
    (reesAlgebra.monomialDegreeOne_mem_grade v.property.1)

def reesOverlapLeftRing : actualReesChart I t →+* reesOverlap I t v :=
  awayMap (ReesG I) (reesAlgebra.monomialDegreeOne_mem_grade v.property.1) rfl

theorem reesOverlap_isLocalization :
    letI := (reesOverlapLeftRing I t v).toAlgebra
    IsLocalization.Away (reesChartRatio I t v) (reesOverlap I t v) :=
  Away.isLocalization_mul (reesAlgebra.monomialDegreeOne_mem_grade t.property.1)
    (reesAlgebra.monomialDegreeOne_mem_grade v.property.1) rfl (by decide : (1 : ℕ) ≠ 0)

theorem reesChartPreimage_isRatio :
    Proj.awayι (ReesG I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : (0 : ℕ) < 1)
      ⁻¹ᵁ Proj.basicOpen (ReesG I) (actualReesMonomial I v) =
    PrimeSpectrum.basicOpen (reesChartRatio I t v) :=
  Proj.awayι_preimage_basicOpen (ReesG I)
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : (0 : ℕ) < 1)
    (reesAlgebra.monomialDegreeOne_mem_grade v.property.1) (by decide : (0 : ℕ) < 1)

theorem reesChartOverlap_opens :
    Proj.basicOpen (ReesG I) (actualReesMonomial I t * actualReesMonomial I v) =
      Proj.basicOpen (ReesG I) (actualReesMonomial I t) ⊓
        Proj.basicOpen (ReesG I) (actualReesMonomial I v) :=
  Proj.basicOpen_mul _ _ _

end
end BiranII
