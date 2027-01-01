import BiranIIOriginalSelectedParameterZeroResidueFlat

/-! The original selected coefficient field is one common factor for
every labelled arm. Existence/open/flat are already checked; equality
of the original physical mark uniquely identifies the same quotient arrow. -/
namespace BiranII.OriginalSelectedParameterZeroResidueUnique
open BiranII.OriginalSelectedParameterZeroResidue BiranII.SelectedEtaleSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalCommonPrincipalParameterZero
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

open BiranII.OriginalSelectedParameterZeroResidueFlat

theorem actual_original_selected_parameter_zero_residue_unique_if_etale
    (t : R) (r : R →+* k) (E : (Spec (CommRingCat.of R)).Opens)
    [IsAffine E.toScheme]
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ originalGluedCommonParameter (k := k) t =
      parameterZero (k := k))
    (_hEt : Etale (E.ι ≫ originalGluedCommonParameter (k := k) t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E) :
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let J : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ J)
    let j : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk J)
    let g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    ∃! α : K ⟶ CommRingCat.of k,
      g ≫ α = 𝟙 (CommRingCat.of k) ∧
      Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) ∧
      IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) := by
  intro C uE J K j g sZero
  let hQ : Function.Surjective j := Ideal.Quotient.mk_surjective
  let _ : IsClosedImmersion (Spec.map j) := IsClosedImmersion.spec_of_surjective j hQ
  let _ : Mono (sZero ≫ E.ι) := by
    change Mono ((Spec.map j ≫ E.toScheme.isoSpec.inv) ≫ E.ι)
    infer_instance
  obtain ⟨α,hg,ha,hO,hF⟩ :=
    actual_original_selected_parameter_zero_residue_is_open_if_etale t r E h0 _hEt hs
  exact ⟨α,⟨hg,ha,hO,hF⟩,fun β hβ =>
    Spec.map_injective ((cancel_mono (sZero ≫ E.ι)).mp (hβ.2.1.trans ha.symm))⟩

end
end BiranII.OriginalSelectedParameterZeroResidueUnique
