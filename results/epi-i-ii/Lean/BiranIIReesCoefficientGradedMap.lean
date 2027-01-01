import BiranIIReesProjGammaInstantiation

/-! The actual coefficientwise graded map of Rees algebras.
No flatness is used to construct the map; the open isomorphism is separate. -/
namespace BiranII
noncomputable section
universe u
variable {A R : Type u} [CommRing A] [CommRing R] (I : Ideal A) (f : A →+* R)

private theorem reesPolynomialMap_mem (x : reesAlgebra I) :
    x.val.map f ∈ reesAlgebra (I.map f) := by
  apply (mem_reesAlgebra_iff _ _).mpr
  intro n
  rw [Polynomial.coeff_map, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem f ((mem_reesAlgebra_iff _ _).mp x.property n)

def reesCoefficientRingMap : reesAlgebra I →+* reesAlgebra (I.map f) :=
  ((Polynomial.mapRingHom f).comp (reesAlgebra I).val.toRingHom).codRestrict
    (reesAlgebra (I.map f)) (reesPolynomialMap_mem I f)

theorem reesCoefficientRingMap_value (x : reesAlgebra I) :
    (reesCoefficientRingMap I f x).val = x.val.map f := rfl

def reesCoefficientGradedMap : ReesG I →+*ᵍ ReesG (I.map f) where
  toRingHom := reesCoefficientRingMap I f
  map_mem := by
    intro n x hx
    obtain ⟨r, hr, hEq⟩ := reesAlgebra.mem_grade_iff.mp hx
    refine reesAlgebra.mem_grade_iff.mpr ⟨f r, ?_, ?_⟩
    · rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem f hr
    · change Polynomial.monomial n (f r) = (reesCoefficientRingMap I f x).val
      rw [reesCoefficientRingMap_value, ← hEq, Polynomial.map_monomial]

theorem reesCoefficientGradedMap_monomial {a : A} (ha : a ∈ I) :
    reesCoefficientGradedMap I f (reesAlgebra.monomialDegreeOne ha) =
    reesAlgebra.monomialDegreeOne (Ideal.mem_map_of_mem f ha) := by
  apply Subtype.ext
  change (Polynomial.monomial 1 a).map f = Polynomial.monomial 1 (f a)
  exact Polynomial.map_monomial f

theorem reesCoefficientGradedMap_constant (a : A) :
    reesCoefficientGradedMap I f (algebraMap A (reesAlgebra I) a) =
      algebraMap R (reesAlgebra (I.map f)) (f a) := by
  apply Subtype.ext
  change (Polynomial.C a).map f = Polynomial.C (f a)
  rw [Polynomial.map_C]

end
end BiranII
