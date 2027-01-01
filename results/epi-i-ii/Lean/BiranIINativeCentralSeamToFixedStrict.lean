import BiranIINativeClosedLineDiagram

/-! The actual selected closed overlap returns to the fixed old
attaching curve through the SAME strict-surface isomorphism. Equality
of the two ambient projections forces equality of the actual arrows
to the original closed strict component (a mono). No alternate seam
or separately chosen comparison of global sections. -/
namespace BiranII.NativeCentralSeamToFixedStrict
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_central_seam_to_fixed_strict_arrow
    {X X₀ R R₀ : Scheme.{u}} (I J : X.IdealSheafData) (I₀ : X₀.IdealSheafData)
    (a : X ⟶ X₀) (eX : I.subscheme ≅ I₀.subscheme)
    (hX : eX.hom ≫ I₀.subschemeι = I.subschemeι ≫ a)
    (eR : R ≅ (I ⊔ J).subscheme) (e₀ : R ≅ R₀)
    (j₀ : R₀ ⟶ I₀.subscheme)
    (hR : e₀.hom ≫ j₀ ≫ I₀.subschemeι = eR.hom ≫ (I ⊔ J).subschemeι ≫ a) :
    let j : (I ⊔ J).subscheme ⟶ I.subscheme :=
      Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left)
    let eT : (I ⊔ J).subscheme ≅ R₀ := eR.symm ≪≫ e₀
    j ≫ eX.hom = eT.hom ≫ j₀ := by
  intro j eT
  have hj : j ≫ I.subschemeι = (I ⊔ J).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι (show I ≤ I ⊔ J from le_sup_left)
  have hLeft : j ≫ eX.hom ≫ I₀.subschemeι = (I ⊔ J).subschemeι ≫ a :=
    (congrArg (fun f => j ≫ f) hX).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ a) hj))
  have he : eR.hom ≫ eT.hom = e₀.hom := by
    simp only [eT,Iso.trans_hom,Iso.symm_hom,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  apply (cancel_mono I₀.subschemeι).mp
  apply (cancel_epi eR.hom).mp
  calc
    _ = eR.hom ≫ (j ≫ eX.hom ≫ I₀.subschemeι) := by simp only [Category.assoc]
    _ = eR.hom ≫ (I ⊔ J).subschemeι ≫ a := congrArg (fun f => eR.hom ≫ f) hLeft
    _ = e₀.hom ≫ j₀ ≫ I₀.subschemeι := hR.symm
    _ = (eR.hom ≫ eT.hom) ≫ j₀ ≫ I₀.subschemeι := congrArg (fun f => f ≫ j₀ ≫ I₀.subschemeι) he.symm
    _ = _ := by simp only [Category.assoc]

end
end BiranII.NativeCentralSeamToFixedStrict
