import EPIPaperIBlowupOpens

/-! Each overlap is exactly the principal open of the ratio in the displayed equation, on both the surface and the strict curve. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A : Type u} [CommRing A] {x y : A} {I : Ideal A}

theorem ambient_overlap (q : Square S i) (p : Square S (opposite i)) :
    q.patch ⁻¹ᵁ p.patch.opensRange =
      (PrimeSpectrum.basicOpen (onFace i S X) : (Spec (.of (Surface i S))).Opens) := by
  have a : surfaceOpen S i ⁻¹ᵁ (surfaceOpen S (opposite i)).opensRange =
      (PrimeSpectrum.basicOpen (ambientRatio S i) : (Spec (.of (SurfaceChart S i))).Opens) := by
    cases i <;> exact native_overlap _ _
  rw [p.patch_range,Square.patch,Scheme.Hom.comp_preimage,a,SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (q.ambient.symm (ambientRatio S i)) = _
  rw [← q.ambient_X,RingEquiv.symm_apply_apply]

theorem curve_overlap (q : Square S i) (p : Square S (opposite i)) :
    q.section ⁻¹ᵁ p.section.opensRange =
      (PrimeSpectrum.basicOpen (sectionMap S i X) : (Spec (.of (Curve S i))).Opens) := by
  have a : curveOpen S i ⁻¹ᵁ (curveOpen S (opposite i)).opensRange =
      (PrimeSpectrum.basicOpen (curveRatio S i) : (Spec (.of (CurveChart S i))).Opens) := by
    cases i <;> exact native_overlap _ _
  rw [p.section_range,Square.section,Scheme.Hom.comp_preimage,a,SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (q.strict.symm (curveRatio S i)) = _
  rw [← q.curve_X,RingEquiv.symm_apply_apply]

theorem closed (S : Expansion K m) (i : Face) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (cut S i) : CommRingCat.of (Surface i S) ⟶ CommRingCat.of (Curve S i))) :=
  IsClosedImmersion.spec_of_surjective _ (cut_surj S i)

end
end EPI.Incidence.Coble.ModifiedChart
