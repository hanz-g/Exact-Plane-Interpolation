import BiranIIOriginalCommonPrincipalParameterZero
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The original selected k-point factors through the exact physical
parameter-zero quotient of the same E. The latter need not equal k:
the conclusion constructs the pointed map and coefficient retraction. -/
namespace BiranII.OriginalSelectedParameterZeroResidue
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalCommonPrincipalParameterZero
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

theorem actual_original_selected_point_factors_through_parameter_zero
    (t : R) (r : R →+* k) (E : (Spec (CommRingCat.of R)).Opens)
    [IsAffine E.toScheme]
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ originalGluedCommonParameter (k := k) t =
      parameterZero (k := k))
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
      Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) := by
  intro C uE J K j g sZero
  let rS : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom r)
  have hRange : Set.range rS ⊆ Set.range E.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : x = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    have hxE : rS x ∈ E := by
      rw [hx]
      exact hs
    exact ⟨⟨rS x, hxE⟩, rfl⟩
  let rE : Spec (CommRingCat.of k) ⟶ E.toScheme := IsOpenImmersion.lift E.ι rS hRange
  have hLift : rE ≫ E.ι = rS := IsOpenImmersion.lift_fac _ _ _
  let μ := originalGluedCommonParameter (k := k) t
  let z₀ := parameterZero (k := k)
  have H : IsPullback sZero (Spec.map g) (E.ι ≫ μ) z₀ :=
    actual_original_common_principal_parameter_zero_cartesian (k := k) t E
  have he : rE ≫ (E.ι ≫ μ) = 𝟙 (Spec (CommRingCat.of k)) ≫ z₀ :=
    (Category.assoc rE E.ι μ).symm.trans
      ((congrArg (· ≫ μ) hLift).trans (h0.trans (Category.id_comp z₀).symm))
  let z : Spec (CommRingCat.of k) ⟶ Spec K :=
    H.lift rE (𝟙 (Spec (CommRingCat.of k))) he
  have hz₁ : z ≫ sZero = rE := H.lift_fst _ _ _
  have hz₂ : z ≫ Spec.map g = 𝟙 (Spec (CommRingCat.of k)) := H.lift_snd _ _ _
  let α : K ⟶ CommRingCat.of k := Spec.preimage z
  have hα : Spec.map α = z := Spec.map_preimage _
  have hg' : Spec.map α ≫ Spec.map g = 𝟙 (Spec (CommRingCat.of k)) :=
    (congrArg (· ≫ Spec.map g) hα).trans hz₂
  have hg : g ≫ α = 𝟙 (CommRingCat.of k) :=
    Spec.map_injective ((Spec.map_comp g α).trans (hg'.trans (Spec.map_id _).symm))
  have ha : Spec.map α ≫ (sZero ≫ E.ι) = rS :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ E.ι) ((congrArg (· ≫ sZero) hα).trans hz₁)).trans hLift)
  exact ⟨α, hg, ha⟩

end
end BiranII.OriginalSelectedParameterZeroResidue
