import BiranIIProjectiveLabelledHyperplaneMap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! Closedness of this exact labelled hyperplane immersion, using the degree-zero localization
API and the existing target Proj cover. No different Proj model and no general theorem are
needed. -/
namespace BiranII.ProjectiveLabelledHyperplaneClosed
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open BiranII.PolynomialDeletePivot BiranII.ProjectiveLabelledHyperplaneMap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {k : Type (max u v)} [CommRing k] (a : σ)
local notation "Pall" => (MvPolynomial σ k)
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "H" => (MvPolynomial.homogeneousSubmodule {b : σ // b ≠ a} k)

theorem projective_labelled_hyperplane_isClosedImmersion :
    IsClosedImmersion (projectiveLabelledHyperplane (k := k) a) := by
  let f : G →+*ᵍ H := projectiveLabelledHyperplaneGraded (k := k) a
  let hf : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f :=
    projective_labelled_hyperplane_irrelevant (k := k) a
  have hfSurj : Function.Surjective f := polynomialDeletePivot_surjective (k := k) a
  have hU : ⨆ s : Σ i : ℕ+, G i, Proj.basicOpen G (s.2 : Pall) = ⊤ :=
    (iSup_congr fun s => (Proj.opensRange_awayι G _ s.2.property s.1.pos).symm).trans
      (Proj.affineOpenCover G).openCover.iSup_opensRange
  change IsClosedImmersion (Proj.map f hf)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hU (fun ⟨i, s, hs⟩ => ?_)
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (e₁ := rfl) (e₂ := Proj.map_preimage_basicOpen f hf s)
      (P := @IsClosedImmersion)]
  have key : (Proj.basicOpenIsoSpec H (f s) (Graded.map_mem f hs) i.pos).inv ≫
      (Proj.map f hf).resLE (Proj.basicOpen G s) (Proj.basicOpen H (f s))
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

end
end BiranII.ProjectiveLabelledHyperplaneClosed
