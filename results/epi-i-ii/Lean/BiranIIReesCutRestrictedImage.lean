import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Restrict

namespace BiranII.ReesCutRestrictedImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- A replacement for the preimage open, with identical image and no
change to the ambient open immersion or the actual cut square. -/
theorem cut_image_comap_eq_of_same_open_range
    {L C F Q X : Scheme.{u}} (j : C ⟶ Q) (ℓ : C ⟶ F)
    (β : Q ⟶ X) (m : F ⟶ X) (U : F.Opens) (r : L ⟶ C)
    [IsOpenImmersion β] [IsOpenImmersion r] [QuasiCompact (U.ι ≫ m)]
    (H : IsPullback j ℓ β m) (hU : r.opensRange = ℓ ⁻¹ᵁ U) :
    ((U.ι ≫ m).ker).comap β = (r ≫ j).ker := by
  let V : C.Opens := ℓ ⁻¹ᵁ U
  let g : V.toScheme ⟶ Q := V.ι ≫ j
  let f : U.toScheme ⟶ X := U.ι ≫ m
  have hRes : IsPullback g (ℓ ∣_ U) β f :=
    ((isPullback_morphismRestrict ℓ U).paste_vert H.flip).flip
  have hKer : f.ker.comap β = g.ker := by
    apply Scheme.IdealSheafData.ext
    funext W
    exact (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion f.ker β W).trans
      (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f g (ℓ ∣_ U) β hRes W).symm
  have hRange : Set.range r = Set.range V.ι := by
    rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι, hU]
  let e : L ≅ V.toScheme := IsOpenImmersion.isoOfRangeEq r V.ι hRange
  have hE : e.hom ≫ V.ι = r := IsOpenImmersion.isoOfRangeEq_hom_fac r V.ι hRange
  have hComp : e.hom ≫ g = r ≫ j :=
    (Category.assoc e.hom V.ι j).symm.trans (congrArg (· ≫ j) hE)
  change f.ker.comap β = (r ≫ j).ker
  exact hKer.trans ((Scheme.Hom.ker_comp_of_isIso e.hom g).symm.trans
    (congrArg (fun (z : L ⟶ Q) => z.ker) hComp))

end
end BiranII.ReesCutRestrictedImage
