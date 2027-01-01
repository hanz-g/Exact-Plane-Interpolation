import BiranIIReesProjActualRead
import BiranIIReesNonzeroChartCover
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty

namespace BiranII
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

def reesNonzeroChartSpecCover : (Proj (ReesG I)).OpenCover :=
  let U : (Proj (ReesG I)).OpenCover :=
    (Proj (ReesG I)).openCoverOfIsOpenCover
      (fun t : actualReesIndex I => Proj.basicOpen (ReesG I) (actualReesMonomial I t))
      (nonzero_rees_charts_cover I)
  U.copy (actualReesIndex I) (fun t => Spec (.of (actualReesChart I t)))
    (fun t => Proj.awayι (ReesG I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1))
    (Equiv.refl _)
    (fun t => (Proj.basicOpenIsoSpec (ReesG I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)).symm)
    (fun _ => rfl)

end
end BiranII
