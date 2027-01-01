import BiranIIOriginalSelectedParameterZeroResidue
import BiranIISelectedEtaleSection
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! If the very same physical parameter map is étale, its actual selected residue map from the actual K cut is an open immersion and hence flat. The previous τ quotients are not claimed flat. -/
namespace BiranII.OriginalSelectedParameterZeroResidueFlat
open BiranII.OriginalSelectedParameterZeroResidue BiranII.SelectedEtaleSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalCommonPrincipalParameterZero
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

theorem actual_original_selected_parameter_zero_residue_is_open_if_etale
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
    ∃ α : K ⟶ CommRingCat.of k,
      g ≫ α = 𝟙 (CommRingCat.of k) ∧
      Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) ∧
      IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) := by
  intro C uE J K j g sZero
  let μ := originalGluedCommonParameter (k := k) t
  let z₀ := parameterZero (k := k)
  have H : IsPullback sZero (Spec.map g) (E.ι ≫ μ) z₀ :=
    actual_original_common_principal_parameter_zero_cartesian (k := k) t E
  let _ : Etale (Spec.map g) :=
    MorphismProperty.of_isPullback (P := @Etale) H _hEt
  obtain ⟨α,hg,ha⟩ := actual_original_selected_point_factors_through_parameter_zero t r E h0 hs
  have hα : Spec.map α ≫ Spec.map g = 𝟙 (Spec (CommRingCat.of k)) :=
    (Spec.map_comp g α).symm.trans ((congrArg Spec.map hg).trans (Spec.map_id _))
  let hOpen : IsOpenImmersion (Spec.map α) :=
    selected_section_isOpenImmersion (Spec.map g) (Spec.map α) hα
  let _ : IsOpenImmersion (Spec.map α) := hOpen
  exact ⟨α,hg,ha,hOpen,inferInstance⟩

end
end BiranII.OriginalSelectedParameterZeroResidueFlat
