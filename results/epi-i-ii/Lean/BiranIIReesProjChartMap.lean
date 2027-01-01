import BiranIIReesCoefficientProjMap
import BiranIIReesCoefficientActualAwayMap

/-! Exact compatibility of the formal Scheme Proj map with the actual
coefficientwise HomogeneousLocalization map on the chosen source and target chart. -/
namespace BiranII
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
noncomputable section
universe u
variable {A R : Type u} [CommRing A] [CommRing R] (I : Ideal A) (f : A →+* R)
  {a : A} (ha : a ∈ I)

theorem reesCoefficientProjMap_awayι_at (q : reesAlgebra (I.map f))
    (hq : reesCoefficientGradedMap I f (reesAlgebra.monomialDegreeOne ha) = q) :
    Proj.awayι (ReesG (I.map f)) q
      (hq ▸ (reesCoefficientGradedMap I f).map_mem
        (reesAlgebra.monomialDegreeOne_mem_grade ha)) (by decide : 0 < 1) ≫
    reesCoefficientProjMap I f =
    Spec.map (CommRingCat.ofHom (reesCoefficientAwayMapAt I f ha q hq)) ≫
      Proj.awayι (ReesG I) (reesAlgebra.monomialDegreeOne ha)
        (reesAlgebra.monomialDegreeOne_mem_grade ha) (by decide : 0 < 1) := by
  subst q
  exact Proj.awayι_comp_map (reesCoefficientGradedMap I f)
    (reesCoefficientGradedMap_irrelevant I f) (by decide : 0 < 1)
    (reesAlgebra.monomialDegreeOne ha) (reesAlgebra.monomialDegreeOne_mem_grade ha)

theorem reesCoefficientProjMap_awayι :
    Proj.awayι (ReesG (I.map f))
      (reesAlgebra.monomialDegreeOne (Ideal.mem_map_of_mem f ha))
      (reesAlgebra.monomialDegreeOne_mem_grade (Ideal.mem_map_of_mem f ha))
      (by decide : 0 < 1) ≫ reesCoefficientProjMap I f =
    Spec.map (CommRingCat.ofHom (reesCoefficientActualAwayMap I f ha)) ≫
      Proj.awayι (ReesG I) (reesAlgebra.monomialDegreeOne ha)
        (reesAlgebra.monomialDegreeOne_mem_grade ha) (by decide : 0 < 1) :=
  reesCoefficientProjMap_awayι_at I f ha _ (reesCoefficientGradedMap_monomial I f ha)

end
end BiranII
