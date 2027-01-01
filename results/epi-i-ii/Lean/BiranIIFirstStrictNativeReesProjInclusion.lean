import BiranIIFirstStrictNativeReesRetraction
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! The strict-surface local Rees map is the genuine Proj of the
previous exact graded coefficient retraction τ↦0 on the original
first blowup center, not flat base change. Its closedness follows
on the same chart localizations. The global strict-surface
schematic-image comparison is a separate atlas step. -/
namespace BiranII.FirstStrictNativeReesProjInclusion
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial reesAlgebra
open BiranII.FirstStrictNativeReesRetraction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {A : Type u} [CommRing A]
local notation "G" m:arg => (grade (originalFirstStrictPolynomialCentre m))
local notation "H" m:arg => (grade m)

theorem actual_original_first_strict_rees_irrelevant (m : Ideal A) :
    HomogeneousIdeal.irrelevant (H m) ≤
      (HomogeneousIdeal.irrelevant (G m)).map (originalFirstStrictReesSpecialize m) := by
  exact HomogeneousIdeal.irrelevant_le_map_of_surjective (originalFirstStrictReesSpecialize m)
    (fun q => ⟨originalFirstStrictReesSection m q, original_first_strict_rees_specialize_section m q⟩)

def originalFirstStrictReesProjInclusion (m : Ideal A) : Proj (H m) ⟶ Proj (G m) :=
  Proj.map (originalFirstStrictReesSpecialize m) (actual_original_first_strict_rees_irrelevant m)

theorem actual_original_first_strict_rees_proj_closed (m : Ideal A) :
    IsClosedImmersion (originalFirstStrictReesProjInclusion m) := by
  let f : G m →+*ᵍ H m := originalFirstStrictReesSpecialize m
  let hf : HomogeneousIdeal.irrelevant (H m) ≤ (HomogeneousIdeal.irrelevant (G m)).map f :=
    actual_original_first_strict_rees_irrelevant m
  have hfSurj : Function.Surjective f :=
    fun a => ⟨originalFirstStrictReesSection m a,original_first_strict_rees_specialize_section m a⟩
  have hU : ⨆ s : (Σ i : ℕ+, (G m) i), Proj.basicOpen (G m)
      (s.2 : reesAlgebra (originalFirstStrictPolynomialCentre m)) = ⊤ :=
    (iSup_congr fun s => (Proj.opensRange_awayι (G m) _ s.2.property s.1.pos).symm).trans
      (Proj.affineOpenCover (G m)).openCover.iSup_opensRange
  change IsClosedImmersion (Proj.map f hf)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hU (fun ⟨i,s,hs⟩ => ?_)
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (e₁ := rfl) (e₂ := Proj.map_preimage_basicOpen f hf s)
      (P := @IsClosedImmersion)]
  have key : (Proj.basicOpenIsoSpec (H m) (f s) (Graded.map_mem f hs) i.pos).inv ≫
      (Proj.map f hf).resLE (Proj.basicOpen (G m) s) (Proj.basicOpen (H m) (f s))
        (Proj.map_preimage_basicOpen f hf s).ge ≫
        (Proj.basicOpenIsoSpec (G m) s hs i.pos).hom = Spec.map (CommRingCat.ofHom (Away.map f s)) := by
    rw [← cancel_mono (Proj.awayι (G m) s hs i.pos), ← Proj.awayι_comp_map f hf i.pos s hs,
      ← Proj.basicOpenIsoSpec_inv_ι, ← Proj.basicOpenIsoSpec_inv_ι, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  have hC := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Away.map f s))
    (Away.map_surjective hfSurj hs)
  rw [← key, MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] at hC
  exact hC

theorem actual_original_first_strict_rees_proj_zero_readback (m : Ideal A) :
    originalFirstStrictReesProjInclusion m ≫ Proj.toSpecZero (G m) =
      Proj.toSpecZero (H m) ≫
        Spec.map (CommRingCat.ofHom (originalFirstStrictReesSpecialize m).gradedZeroRingHom) :=
  Proj.map_toSpecZero (originalFirstStrictReesSpecialize m) (actual_original_first_strict_rees_irrelevant m)

theorem actual_original_first_strict_rees_proj_chart_readback (m : Ideal A)
    (s : reesAlgebra (originalFirstStrictPolynomialCentre m)) :
    (originalFirstStrictReesProjInclusion m) ⁻¹ᵁ Proj.basicOpen (G m) s =
      Proj.basicOpen (H m) (originalFirstStrictReesSpecialize m s) :=
  Proj.map_preimage_basicOpen (originalFirstStrictReesSpecialize m)
    (actual_original_first_strict_rees_irrelevant m) s

end
end BiranII.FirstStrictNativeReesProjInclusion
