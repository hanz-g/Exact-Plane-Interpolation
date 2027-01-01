import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Localization.Away.Basic

/-! Principal refinement in three steps, for the rings, the underlying spaces and the schemes.
The resulting witness records the maps, the scalar equality and containment of the point. -/
noncomputable section
namespace EPI.ActualAffinePolynomialCommonRefinement
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]
private abbrev S (d : R) := Spec (CommRingCat.of (Localization.Away d))
private abbrev X := Spec (CommRingCat.of R)

def localizationArrow (d : R) : S d ⟶ X (R := R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away d)))

theorem refine_basic_open_at_point
    (V : TopologicalSpace.Opens (PrimeSpectrum R)) (x : PrimeSpectrum R)
    (hx : x ∈ V) (D : R) (hD : x ∈ PrimeSpectrum.basicOpen D) :
    ∃ b : R, x ∈ PrimeSpectrum.basicOpen (D*b) ∧ PrimeSpectrum.basicOpen (D*b) ≤ V := by
  obtain ⟨_,⟨b,rfl⟩,hb,hbV⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hx V.isOpen
  have hO : PrimeSpectrum.basicOpen (D*b) =
      PrimeSpectrum.basicOpen D ⊓ PrimeSpectrum.basicOpen b := PrimeSpectrum.basicOpen_mul _ _
  refine ⟨b,?_,?_⟩
  · rw [hO]
    exact ⟨hD,hb⟩
  · rw [hO]
    exact inf_le_right.trans hbV

private theorem old_denominator_isUnit (D b : R) :
    IsUnit (algebraMap R (Localization.Away (D*b)) D) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (D*b)) (D*b)
  rw [map_mul] at h
  exact (IsUnit.mul_iff.mp h).1

def refineLocalizationRingMap (D b : R) : Localization.Away D →+* Localization.Away (D*b) :=
  IsLocalization.Away.lift D (old_denominator_isUnit D b)

theorem refineLocalizationRingMap_comp (D b : R) :
    (refineLocalizationRingMap D b).comp (algebraMap R (Localization.Away D)) =
      algebraMap R (Localization.Away (D*b)) :=
  IsLocalization.Away.lift_comp (S := Localization.Away D)
    (g := algebraMap R (Localization.Away (D*b))) D (old_denominator_isUnit D b)

theorem refineLocalizationArrow_comp (D b : R) :
    Spec.map (CommRingCat.ofHom (refineLocalizationRingMap D b)) ≫
      localizationArrow D = localizationArrow (D*b) := by
  unfold localizationArrow
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (refineLocalizationRingMap_comp D b))

theorem refinementArrow_factors_open
    {Y : Scheme.{u}} (g : X (R := R) ⟶ Y) (U : Y.Opens)
    (d : R) (hd : PrimeSpectrum.basicOpen d ≤ g ⁻¹ᵁ U) :
    ∃ f : S d ⟶ U.toScheme, f ≫ U.ι = localizationArrow d ≫ g := by
  have hRange : Set.range (localizationArrow d ≫ g) ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    have hz : localizationArrow d z ∈ PrimeSpectrum.basicOpen d := by
      rw [← Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) d]
      exact ⟨z,rfl⟩
    have hy : g (localizationArrow d z) ∈ U := (Scheme.Hom.mem_preimage g).mp (hd hz)
    exact ⟨⟨_,hy⟩,rfl⟩
  let f := IsOpenImmersion.lift U.ι (localizationArrow d ≫ g) hRange
  exact ⟨f,IsOpenImmersion.lift_fac _ _ _⟩

structure PrincipalRefinementData {Y : Scheme.{u}} (g : X (R := R) ⟶ Y)
    (U : Y.Opens) (x : PrimeSpectrum R) (D : R) where
  d : R
  contains : x ∈ PrimeSpectrum.basicOpen d
  ρ : Localization.Away D →+* Localization.Away d
  f : S d ⟶ U.toScheme
  scalar : ρ.comp (algebraMap R (Localization.Away D)) = algebraMap R (Localization.Away d)
  localization : Spec.map (CommRingCat.ofHom ρ) ≫ localizationArrow D = localizationArrow d
  over : f ≫ U.ι = localizationArrow d ≫ g

theorem actual_principal_refinement_with_old_denominator
    {Y : Scheme.{u}} (g : X (R := R) ⟶ Y) (x : PrimeSpectrum R) (U : Y.Opens)
    (hx : g x ∈ U) (D : R) (hD : x ∈ PrimeSpectrum.basicOpen D) :
    Nonempty (PrincipalRefinementData g U x D) := by
  have hxV : x ∈ g ⁻¹ᵁ U := (Scheme.Hom.mem_preimage g).mpr hx
  obtain ⟨b,hb,hU⟩ := refine_basic_open_at_point (g ⁻¹ᵁ U) x hxV D hD
  obtain ⟨f,hf⟩ := refinementArrow_factors_open g U (D*b) hU
  exact ⟨⟨D*b,hb,refineLocalizationRingMap D b,f,refineLocalizationRingMap_comp D b,
    refineLocalizationArrow_comp D b,hf⟩⟩

end EPI.ActualAffinePolynomialCommonRefinement
