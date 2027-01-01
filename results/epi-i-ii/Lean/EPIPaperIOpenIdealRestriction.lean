import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Only open-immersion restriction of ideal powers and a closed-fibre
kernel dictionary. No scheme is assumed affine. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OpenIdealRestriction

universe u
noncomputable section
variable {X Y : Scheme.{u}}

private theorem restricted_ideal_map (j : X ⟶ Y) [IsOpenImmersion j]
    (I : Y.IdealSheafData) (U : X.affineOpens) :
    (I.comap j).ideal U =
      (I.ideal ⟨j ''ᵁ U.val, U.property.image_of_isOpenImmersion j⟩).map
        (j.appIso U.val).hom.hom :=
  (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I j U).trans
    (Ideal.comap_symm (j.appIso U.val).commRingCatIsoToRingEquiv)

private theorem restrict_mul (j : X ⟶ Y) [IsOpenImmersion j]
    (I J : Y.IdealSheafData) :
    (I * J).comap j = I.comap j * J.comap j := by
  apply Scheme.IdealSheafData.ext
  funext U
  let V : Y.affineOpens := ⟨j ''ᵁ U.val, U.property.image_of_isOpenImmersion j⟩
  let ρ := (j.appIso U.val).hom.hom
  have hL : ((I * J).comap j).ideal U = (I.ideal V * J.ideal V).map ρ :=
    restricted_ideal_map j (I * J) U
  have hR : (I.comap j * J.comap j).ideal U =
      ((I.comap j).ideal U) * ((J.comap j).ideal U) := rfl
  exact hL.trans ((Ideal.map_mul ρ (I.ideal V) (J.ideal V)).trans
    ((congrArg₂ (· * ·) (restricted_ideal_map j I U).symm
      (restricted_ideal_map j J U).symm).trans hR.symm))

private def restrictionMonoidHom (j : X ⟶ Y) [IsOpenImmersion j] :
    Y.IdealSheafData →* X.IdealSheafData where
  toFun I := I.comap j
  map_one' := by
    change (⊤ : Y.IdealSheafData).comap j = (⊤ : X.IdealSheafData)
    exact Scheme.IdealSheafData.comap_top j
  map_mul' I J := restrict_mul j I J

/-- Restrict a finite individually weighted ideal product across the same
open immersion, including zero weights and the empty product. -/
theorem comap_finset_product_powers (j : X ⟶ Y) [IsOpenImmersion j]
    {ι : Type*} (s : Finset ι) (I : ι → Y.IdealSheafData) (n : ι → ℕ) :
    (∏ i ∈ s, I i ^ n i).comap j = ∏ i ∈ s, (I i).comap j ^ n i := by
  let R := restrictionMonoidHom j
  change R (∏ i ∈ s, I i ^ n i) = ∏ i ∈ s, R (I i) ^ n i
  exact (map_prod R (fun i => I i ^ n i) s).trans
    (Finset.prod_congr rfl (fun i _ => map_pow R (I i) (n i)))

/-- For a named Cartesian fibre of a closed immersion, use the kernel of
its given inclusion, not the reduced ideal of its support. -/
theorem cartesian_closed_fibre_ker {S E : Scheme.{u}}
    (π : Y ⟶ X) (m : S ⟶ X) [IsClosedImmersion m]
    (e : E ⟶ Y) (a : E ⟶ S) (h : IsPullback e a π m) :
    e.ker = m.ker.comap π := by
  let r := pullback.fst π m
  let F := h.isoPullback
  have he : F.hom ≫ r = e := h.isoPullback_hom_fst
  exact (congrArg (fun g : E ⟶ Y => g.ker) he).symm.trans
    ((Scheme.Hom.ker_comp_of_isIso F.hom r).trans
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion m π))

end
end EPIPaperI.OpenIdealRestriction
