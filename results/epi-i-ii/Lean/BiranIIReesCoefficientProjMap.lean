import BiranIIReesCoefficientGradedMap
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! The actual map of Proj's from the coefficientwise Rees map. -/
namespace BiranII
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u
variable {A R : Type u} [CommRing A] [CommRing R] (I : Ideal A) (f : A →+* R)

theorem reesCoefficientGradedMap_irrelevant :
    HomogeneousIdeal.irrelevant (ReesG (I.map f)) ≤
      (HomogeneousIdeal.irrelevant (ReesG I)).map (reesCoefficientGradedMap I f) := by
  let J := I.map f
  have hI : Ideal.span (Set.range fun a : I => a.val) = I := by
    have hSet : Set.range (fun a : I => a.val) = (I : Set A) := by
      ext a
      exact ⟨fun ⟨b,h⟩ => h ▸ b.property, fun ha => ⟨⟨a,ha⟩,rfl⟩⟩
    rw [hSet, Ideal.span_eq]
  have hJ : Ideal.span (Set.range fun a : I => f a.val) = J := by
    change _ = I.map f
    calc
      _ = (Ideal.span (Set.range fun a : I => a.val)).map f := by
        rw [Ideal.map_span]
        exact congrArg Ideal.span (Set.range_comp' (fun x : A => f x) (fun a : I => a.val))
      _ = I.map f := congrArg (fun J : Ideal A => J.map f) hI
  have eI := reesAlgebra.irrelevant_eq_span_monomialDegreeOne hI
  have eJ := reesAlgebra.irrelevant_eq_span_monomialDegreeOne hJ
  change (HomogeneousIdeal.irrelevant (ReesG J)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (ReesG I)).toIdeal).map (reesCoefficientGradedMap I f).toRingHom
  rw [eJ, eI, Ideal.map_span]
  apply Ideal.span_mono
  rintro z ⟨a,hz⟩
  refine ⟨reesAlgebra.monomialDegreeOne a.property, ?_, ?_⟩
  · exact ⟨a,rfl⟩
  · exact (reesCoefficientGradedMap_monomial I f a.property).trans hz

def reesCoefficientProjMap : Proj (ReesG (I.map f)) ⟶ Proj (ReesG I) :=
  Proj.map (reesCoefficientGradedMap I f) (reesCoefficientGradedMap_irrelevant I f)

theorem reesCoefficientProjMap_preimage (a : A) (ha : a ∈ I) :
    (reesCoefficientProjMap I f) ⁻¹ᵁ Proj.basicOpen (ReesG I) (reesAlgebra.monomialDegreeOne ha) =
    Proj.basicOpen (ReesG (I.map f)) (reesAlgebra.monomialDegreeOne (Ideal.mem_map_of_mem f ha)) := by
  rw [reesCoefficientProjMap, Proj.map_preimage_basicOpen, reesCoefficientGradedMap_monomial]

end
end BiranII
