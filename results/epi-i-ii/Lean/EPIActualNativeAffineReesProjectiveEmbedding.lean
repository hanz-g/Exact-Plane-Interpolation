import BiranIINativeReesProjectiveScalarStructure
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! A genuine affine Rees blowup with specified generating coordinates
is a closed subscheme of ordinary projective space over its actual
coefficient ring. The map is the previously verified native homogeneous
coordinate map, not a new projective model. -/
namespace EPI.ActualNativeAffineReesProjectiveEmbedding
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open BiranII.NativeReesHomogeneousCoordinates BiranII.NativeReesProjectiveScalarStructure
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {S : Type (max u v)} [CommRing S]
variable (J : Ideal S) (x : σ → S) (hx : ∀ a, x a ∈ J)

local notation "G" => (MvPolynomial.homogeneousSubmodule σ S)
local notation "T" => (reesAlgebra.grade J)

theorem actual_native_rees_homogeneous_coordinates_surjective
    (hJ : Ideal.span (Set.range x) = J) :
    Function.Surjective (nativeReesHomogeneousCoordinates (RingHom.id S) J x hx) := by
  let m : σ → reesAlgebra J := fun a => monomialDegreeOne (hx a)
  let F : MvPolynomial σ S →ₐ[S] reesAlgebra J := MvPolynomial.aeval m
  have hgen : Algebra.adjoin S (Set.range m) = ⊤ :=
    reesAlgebra.adjoin_range_monomialDegreeOne_eq_top hJ
  have hF : F.range = ⊤ := (MvPolynomial.aeval_range m).trans hgen
  have hs : Function.Surjective F := fun y =>
    hF.ge (show y ∈ (⊤ : Subalgebra S (reesAlgebra J)) from trivial)
  intro y
  obtain ⟨p,hp⟩ := hs y
  refine ⟨p,?_⟩
  change MvPolynomial.eval₂Hom ((algebraMap S (reesAlgebra J)).comp (RingHom.id S)) m p = y
  rw [RingHom.comp_id]
  exact hp

theorem actual_native_rees_projective_coordinates_closed
    (hJ : Ideal.span (Set.range x) = J) :
    IsClosedImmersion (nativeReesProjectiveCoordinates (RingHom.id S) J x hx hJ) := by
  let f : G →+*ᵍ T := nativeReesHomogeneousCoordinates (RingHom.id S) J x hx
  let hf : HomogeneousIdeal.irrelevant T ≤ (HomogeneousIdeal.irrelevant G).map f :=
    native_rees_homogeneous_coordinates_irrelevant (RingHom.id S) J x hx hJ
  have hfSurj : Function.Surjective f :=
    actual_native_rees_homogeneous_coordinates_surjective J x hx hJ
  have hU : ⨆ s : (Σ i : ℕ+, G i), Proj.basicOpen G
      (s.2 : MvPolynomial σ S) = ⊤ :=
    (iSup_congr fun s => (Proj.opensRange_awayι G _ s.2.property s.1.pos).symm).trans
      (Proj.affineOpenCover G).openCover.iSup_opensRange
  change IsClosedImmersion (Proj.map f hf)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hU (fun ⟨i,s,hs⟩ => ?_)
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (e₁ := rfl) (e₂ := Proj.map_preimage_basicOpen f hf s)
      (P := @IsClosedImmersion)]
  have key : (Proj.basicOpenIsoSpec T (f s) (Graded.map_mem f hs) i.pos).inv ≫
      (Proj.map f hf).resLE (Proj.basicOpen G s) (Proj.basicOpen T (f s))
        (Proj.map_preimage_basicOpen f hf s).ge ≫
        (Proj.basicOpenIsoSpec G s hs i.pos).hom = Spec.map (CommRingCat.ofHom (Away.map f s)) := by
    rw [← cancel_mono (Proj.awayι G s hs i.pos), ← Proj.awayι_comp_map f hf i.pos s hs,
      ← Proj.basicOpenIsoSpec_inv_ι, ← Proj.basicOpenIsoSpec_inv_ι, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  have hC := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Away.map f s))
    (Away.map_surjective hfSurj hs)
  rw [← key, MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] at hC
  exact hC

theorem actual_native_rees_projective_embedding
    (hJ : Ideal.span (Set.range x) = J) :
    IsClosedImmersion (nativeReesProjectiveCoordinates (RingHom.id S) J x hx hJ) ∧
      nativeReesProjectiveCoordinates (RingHom.id S) J x hx hJ ≫ Proj.toSpecCoeff G =
        Proj.toSpecCoeff T := by
  refine ⟨actual_native_rees_projective_coordinates_closed J x hx hJ,?_⟩
  have h := native_rees_projective_preserves_original_scalar (RingHom.id S) J x hx hJ
  change nativeReesProjectiveCoordinates (RingHom.id S) J x hx hJ ≫ Proj.toSpecCoeff G =
    Proj.toSpecCoeff T ≫ Spec.map (𝟙 (CommRingCat.of S)) at h
  simpa only [Spec.map_id, Category.comp_id] using h

end
end EPI.ActualNativeAffineReesProjectiveEmbedding
