import BiranIIBaseChangedProjGamma
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! Graded interfaces are fed to concrete wrappers explicitly. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

abbrev ReesC := ↥(reesAlgebra I)
abbrev ReesG : ℕ → Submodule A (ReesC I) := reesAlgebra.grade I

def reesProjGammaCat : CommRingCat.{u} :=
  @projGlobalRing (ReesC I) (Submodule A (ReesC I))
    (Subalgebra.toCommRing (reesAlgebra I)) Submodule.setLike Submodule.addSubgroupClass
    (ReesG I) (reesAlgebra.gradedAlgebra (I := I))

instance reesProjGammaAlgebra : Algebra A (reesProjGammaCat I) :=
  @projGammaAlgebra (ReesC I) (Submodule A (ReesC I))
    (Subalgebra.toCommRing (reesAlgebra I)) Submodule.setLike Submodule.addSubgroupClass
    (ReesG I) (reesAlgebra.gradedAlgebra (I := I)) A inferInstance (reesAlgebra.gradeZeroEquiv I).toRingHom

end
end BiranII
