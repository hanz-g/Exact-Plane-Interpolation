import BiranIIReesProjGammaInstantiation
import BiranIIActualOpenPullback
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

set_option maxHeartbeats 45000
set_option synthInstance.maxHeartbeats 4000

/-! The actual Rees chart restriction, without importing the separate chart algebra/descent chain. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

abbrev reesProjGamma := (reesProjGammaCat I).carrier

/-- Nonzero index for a principal homogeneous Rees chart. -/
abbrev actualReesIndex := {a : A // a ∈ I ∧ a ≠ 0}
abbrev actualReesMonomial (t : actualReesIndex I) : reesAlgebra I :=
  reesAlgebra.monomialDegreeOne t.property.1
def actualReesChart (t : actualReesIndex I) : Type u :=
  Away (ReesG I) (actualReesMonomial I t)

instance actualReesChartCommRing (t : actualReesIndex I) : CommRing (actualReesChart I t) :=
  HomogeneousLocalization.homogeneousLocalizationCommRing
    (𝒜 := ReesG I) (x := Submonoid.powers (actualReesMonomial I t))

instance actualReesChartAlgebra (t : actualReesIndex I) : Algebra A (actualReesChart I t) :=
  HomogeneousLocalization.algebra (ReesG I) (Submonoid.powers (actualReesMonomial I t))

def actualReesProjReadRing (t : actualReesIndex I) : reesProjGamma I →+* actualReesChart I t :=
  projChartStructureRead (reesAlgebra.grade I) (actualReesMonomial I t)
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)

theorem actualRees_read_coeff (t : actualReesIndex I) (a : A) :
    actualReesProjReadRing I t (algebraMap A (reesProjGamma I) a) =
      algebraMap A (actualReesChart I t) a := by
  exact projGamma_read_coeff (ReesG I) (reesAlgebra.gradeZeroEquiv I).toRingHom a
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)

def actualReesProjRead (t : actualReesIndex I) : reesProjGamma I →ₐ[A] actualReesChart I t where
  toRingHom := actualReesProjReadRing I t
  commutes' := actualRees_read_coeff I t

theorem actualReesMonomial_ne_zero (t : actualReesIndex I) : actualReesMonomial I t ≠ 0 := by
  intro h
  apply t.property.2
  exact (Polynomial.monomial_eq_zero_iff t.val 1).mp (congrArg Subtype.val h)

variable [IsDomain A]
theorem actualReesProjRead_injective (t : actualReesIndex I) :
    Function.Injective (actualReesProjRead I t) := by
  let f : reesAlgebra I := actualReesMonomial I t
  let S := Submonoid.powers f
  have : IsDomain (Localization.Away f) :=
    IsLocalization.Away.isDomain (S := Localization.Away f) (actualReesMonomial_ne_zero I t)
  have : Nontrivial (Away (ReesG I) f) := by
    refine ⟨⟨0, 1, fun e => (zero_ne_one : (0 : Localization.Away f) ≠ 1) ?_⟩⟩
    simpa only [val_zero, val_one] using congrArg (HomogeneousLocalization.val (𝒜 := ReesG I) (x := S)) e
  exact actualProjStructureRead_injective (ReesG I) f
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)

end
end BiranII
