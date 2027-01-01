import BiranIIReesProjActualRead
import BiranIIReesTwoGeneratorChart

namespace BiranII
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

def reesProjToBaseSpec : Proj (ReesG I) ⟶ Spec (.of A) :=
  Proj.toSpecZero (ReesG I) ≫
    Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv I).toRingHom)

theorem reesActualChart_awayι_projToBaseSpec (t : actualReesIndex I) :
    Proj.awayι (ReesG I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1) ≫
      reesProjToBaseSpec I =
    Spec.map (CommRingCat.ofHom (algebraMap A (actualReesChart I t))) := by
  rw [reesProjToBaseSpec, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  refine congrArg (fun g : A →+* actualReesChart I t => Spec.map (CommRingCat.ofHom g)) ?_
  exact RingHom.ext (fun x => congrArg
    (fromZeroRingHom (ReesG I) (Submonoid.powers (actualReesMonomial I t)))
    (reesAlgebra.gradeZeroEquiv_apply I x))

end
end BiranII
