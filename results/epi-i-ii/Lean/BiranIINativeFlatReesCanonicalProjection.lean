import BiranIINativeFlatReesCoeffBaseChange

/-! The flat coefficient comparison is the canonical graded scalar-extension map,
not an unspecified isomorphism of its source. This pins the map used for the
original selected vertical chart and its positive twisting adjoint. -/
namespace BiranII.NativeFlatReesCanonicalProjection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open reesAlgebra TauCeti.GradedAlgebra
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (I : Ideal R)

def nativeFlatReesScalarGradedMap : grade I →+*ᵍ grade (I.map (algebraMap R S)) :=
  (baseChangeGradedAlgHom I S).toGradedRingHom.comp (baseChangeMap S (grade I))

theorem nativeFlatReesScalarGradedIrrelevant :
    HomogeneousIdeal.irrelevant (grade (I.map (algebraMap R S))) ≤
      (HomogeneousIdeal.irrelevant (grade I)).map
        (nativeFlatReesScalarGradedMap (S := S) I) :=
  HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S (grade I))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (baseChangeGradedAlgHom_surjective I S))

variable [Module.Flat R S]

def nativeFlatReesScalarIso :
    Proj (grade (I.map (algebraMap R S))) ≅ Proj (fun n => (grade I n).baseChange S) :=
  Proj.mapIso (baseChangeGradedAlgHom I S).toGradedRingHom
    (baseChangeGradedAlgHomSymm I S).toGradedRingHom
    (baseChangeGradedAlgHom_rightInverse I S) (baseChangeGradedAlgHom_leftInverse I S)

theorem native_flat_rees_scalar_projection_eq :
    (nativeFlatReesScalarIso (S := S) I).hom ≫ Proj.baseChangeProjection (grade I) S =
      Proj.map (nativeFlatReesScalarGradedMap (S := S) I)
        (nativeFlatReesScalarGradedIrrelevant (S := S) I) := by
  rw [nativeFlatReesScalarIso, Proj.mapIso_hom, Proj.baseChangeProjection_def,
    ← Proj.map_comp]
  exact Proj.map_congr (by rfl) _ _

theorem actual_native_flat_rees_canonical_projection_cartesian :
    IsPullback (Proj.map (nativeFlatReesScalarGradedMap (S := S) I)
      (nativeFlatReesScalarGradedIrrelevant (S := S) I))
      (Proj.toSpecCoeff (grade (I.map (algebraMap R S)))) (Proj.toSpecCoeff (grade I))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let e := nativeFlatReesScalarIso (S := S) I
  let f := baseChangeGradedAlgHom I S
  have he : e.hom ≫ Proj.toSpecCoeff (fun n => (grade I n).baseChange S) =
      Proj.toSpecCoeff (grade (I.map (algebraMap R S))) := by
    change (nativeFlatReesScalarIso (S := S) I).hom ≫ _ = _
    rw [nativeFlatReesScalarIso, Proj.mapIso_hom]
    exact Proj.map_toSpecCoeff _ _ _ fun s => Subtype.ext (f.commutes s)
  rw [← native_flat_rees_scalar_projection_eq]
  change IsPullback (e.hom ≫ Proj.baseChangeProjection (grade I) S) _ _ _
  refine (Proj.isPullback_baseChange (grade I) S).of_iso e.symm (.refl _) (.refl _) (.refl _)
      ?_ ?_ ?_ ?_
  · simp [-Proj.mapIso_hom, -Proj.mapIso_inv]
  · simp [← he, -Proj.mapIso_hom, -Proj.mapIso_inv]
  · simp
  · simp

end
end BiranII.NativeFlatReesCanonicalProjection
