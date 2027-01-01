import BiranIIReesCoefficientGradedMap
import BiranIIReesProjActualRead

/-! Compare the actual degree-zero map with normalization at a provably
equal chosen degree-one denominator. No scalar-field or chart renaming. -/
namespace BiranII
open AlgebraicGeometry HomogeneousLocalization
noncomputable section
universe u
variable {A R : Type u} [CommRing A] [CommRing R] (I : Ideal A) (f : A →+* R)
  {a : A} (ha : a ∈ I)

def reesCoefficientAwayMapAt (q : reesAlgebra (I.map f))
    (hq : reesCoefficientGradedMap I f (reesAlgebra.monomialDegreeOne ha) = q) :
    Away (ReesG I) (reesAlgebra.monomialDegreeOne ha) →+*
      Away (ReesG (I.map f)) q := by
  rw [← hq]
  exact Away.map (reesCoefficientGradedMap I f) (reesAlgebra.monomialDegreeOne ha)

theorem reesCoefficientAwayMapAt_mk (q : reesAlgebra (I.map f))
    (hq : reesCoefficientGradedMap I f (reesAlgebra.monomialDegreeOne ha) = q)
    (n : ℕ) (x : reesAlgebra I) (hx : x ∈ ReesG I (n • (1 : ℕ))) :
    reesCoefficientAwayMapAt I f ha q hq
      (Away.mk (ReesG I) (reesAlgebra.monomialDegreeOne_mem_grade ha) n x hx) =
      Away.mk (ReesG (I.map f))
        (hq ▸ (reesCoefficientGradedMap I f).map_mem
          (reesAlgebra.monomialDegreeOne_mem_grade ha)) n
        (reesCoefficientGradedMap I f x) ((reesCoefficientGradedMap I f).map_mem hx) := by
  subst q
  exact Away.map_mk (reesCoefficientGradedMap I f) _ _ n x hx

def reesCoefficientActualAwayMap :
    Away (ReesG I) (reesAlgebra.monomialDegreeOne ha) →+*
      Away (ReesG (I.map f)) (reesAlgebra.monomialDegreeOne (Ideal.mem_map_of_mem f ha)) :=
  reesCoefficientAwayMapAt I f ha _ (reesCoefficientGradedMap_monomial I f ha)

theorem reesCoefficientActualAwayMap_mk
    (n : ℕ) (x : reesAlgebra I) (hx : x ∈ ReesG I (n • (1 : ℕ))) :
    reesCoefficientActualAwayMap I f ha
      (Away.mk (ReesG I) (reesAlgebra.monomialDegreeOne_mem_grade ha) n x hx) =
      Away.mk (ReesG (I.map f))
        (reesAlgebra.monomialDegreeOne_mem_grade (Ideal.mem_map_of_mem f ha)) n
        (reesCoefficientGradedMap I f x) ((reesCoefficientGradedMap I f).map_mem hx) :=
  reesCoefficientAwayMapAt_mk I f ha _ _ n x hx

end
end BiranII
