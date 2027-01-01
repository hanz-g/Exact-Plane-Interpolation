import BiranIINativeFlatReesCanonicalProjection
import Mathlib.RingTheory.Flat.Localization

/-! The actual principal smaller base of the marked native Rees chart
has a genuine native Rees chart, with the canonical graded coefficient map.
Its literal image is exactly the preimage of the chosen principal open.
The original mark is not replaced. -/
namespace BiranII.NativeReesPrincipalLocalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open BiranII.NativeFlatReesCanonicalProjection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_rees_principal_localization
    {A : Type u} [CommRing A] (J : Ideal A) (g : A) :
    let B := Localization.Away g
    let JB := J.map (algebraMap A B)
    let p : Proj (grade JB) ⟶ Proj (grade J) :=
      Proj.map (nativeFlatReesScalarGradedMap (S := B) J)
        (nativeFlatReesScalarGradedIrrelevant (S := B) J)
    let q : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A B))
    IsPullback p (Proj.toSpecCoeff (grade JB)) (Proj.toSpecCoeff (grade J)) q ∧
      IsOpenImmersion p ∧
      Set.range p = ((Proj.toSpecCoeff (grade J)) ⁻¹ᵁ PrimeSpectrum.basicOpen g :
        Set ↥(Proj (grade J))) := by
  intro B JB p q
  let _ : Module.Flat A B := by infer_instance
  have H : IsPullback p (Proj.toSpecCoeff (grade JB)) (Proj.toSpecCoeff (grade J)) q :=
    actual_native_flat_rees_canonical_projection_cartesian (S := B) J
  let _ : IsOpenImmersion q := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))))
    infer_instance
  have hp : IsOpenImmersion p := MorphismProperty.of_isPullback (P := @IsOpenImmersion) H.flip
    (inferInstanceAs (IsOpenImmersion q))
  let _ : IsOpenImmersion p := hp
  have hr : p.opensRange = (H.isoPullback.inv ≫ p).opensRange :=
    (Scheme.Hom.opensRange_comp_of_isIso H.isoPullback.inv p).symm
  have hR : p.opensRange = (Proj.toSpecCoeff (grade J)) ⁻¹ᵁ PrimeSpectrum.basicOpen g := by
    calc
      _ = (H.isoPullback.inv ≫ p).opensRange := hr
      _ = (pullback.fst (Proj.toSpecCoeff (grade J)) q).opensRange :=
        by
          apply TopologicalSpace.Opens.ext
          rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange, H.isoPullback_inv_fst]
      _ = _ := by
        rw [Scheme.Hom.opensRange_pullbackFst]
        have hq : q.opensRange = (PrimeSpectrum.basicOpen g : (Spec (CommRingCat.of A)).Opens) :=
          Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) g
        exact congrArg (fun W : (Spec (CommRingCat.of A)).Opens =>
          (Proj.toSpecCoeff (grade J)) ⁻¹ᵁ W) hq
  exact ⟨H,hp,(Scheme.Hom.coe_opensRange p).symm.trans (congrArg
    (fun V : (Proj (grade J)).Opens => (V : Set ↥(Proj (grade J)))) hR)⟩

end
end BiranII.NativeReesPrincipalLocalization
