import Mathlib.AlgebraicGeometry.Restrict

/-! Off-support seam of an open affine chart. The actual two arrows
are parameters so the Cartesian proof never unfolds a Rees algebra. -/
namespace BiranII.OpenChartOffSupportSeam
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u

variable {P S X : Scheme.{u}} (j : S ⟶ X) [IsOpenImmersion j]
variable (O : X.Opens) (hV : O ≤ j.opensRange)

def offSupportBaseIso : (j ⁻¹ᵁ O).toScheme ≅ O.toScheme := by
  have hImg : j ''ᵁ (j ⁻¹ᵁ O) = O :=
    (j.image_preimage_eq_opensRange_inf O).trans (inf_eq_right.mpr hV)
  exact j.isoImage (j ⁻¹ᵁ O) ≪≫ X.isoOfEq hImg

theorem offSupportBaseIso_inv_over :
    (offSupportBaseIso j O hV).inv ≫ (j ⁻¹ᵁ O).ι ≫ j = O.ι := by
  dsimp only [offSupportBaseIso, Iso.trans_inv]
  rw [Category.assoc, Scheme.Hom.isoImage_inv_ι, Scheme.isoOfEq_inv_ι]

variable (p : P ⟶ S) (hIso : IsIso (p ∣_ (j ⁻¹ᵁ O)))

def offSupportSeamIso : O.toScheme ≅ (p ⁻¹ᵁ (j ⁻¹ᵁ O)).toScheme := by
  let _ : IsIso (p ∣_ (j ⁻¹ᵁ O)) := hIso
  exact (offSupportBaseIso j O hV).symm ≪≫ (asIso (p ∣_ (j ⁻¹ᵁ O))).symm

def offSupportSeamLift : O.toScheme ⟶ P :=
  (offSupportSeamIso j O hV p hIso).hom ≫ (p ⁻¹ᵁ (j ⁻¹ᵁ O)).ι

theorem offSupportSeam_cartesian :
    IsPullback (offSupportSeamLift j O hV p hIso) (𝟙 O.toScheme) (p ≫ j) O.ι := by
  let U : S.Opens := j ⁻¹ᵁ O
  let s : U.toScheme ≅ O.toScheme := offSupportBaseIso j O hV
  let e : O.toScheme ≅ (p ⁻¹ᵁ U).toScheme := offSupportSeamIso j O hV p hIso
  let g : O.toScheme ⟶ P := offSupportSeamLift j O hV p hIso
  let _ : IsIso (p ∣_ U) := hIso
  have hi : e.hom ≫ (p ∣_ U) = s.inv := by
    change (s.inv ≫ (asIso (p ∣_ U)).inv) ≫ (p ∣_ U) = s.inv
    have hn : (asIso (p ∣_ U)).inv ≫ (p ∣_ U) = 𝟙 U.toScheme :=
      (asIso (p ∣_ U)).inv_hom_id
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f : U.toScheme ⟶ U.toScheme => s.inv ≫ f) hn).trans (Category.comp_id _))
  have H : IsPullback (𝟙 O.toScheme) g (s.inv ≫ U.ι) p := by
    refine (isPullback_morphismRestrict p U).of_iso' e s.symm (Iso.refl _) (Iso.refl _)
      (hi.trans (Category.id_comp _).symm) ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hj : (s.inv ≫ U.ι) ≫ j = O.ι :=
    (Category.assoc _ _ _).trans (offSupportBaseIso_inv_over j O hV)
  have Hlow : IsPullback (𝟙 O.toScheme) (s.inv ≫ U.ι) O.ι j :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans hj.symm⟩
  simpa only [Category.id_comp] using H.flip.paste_vert Hlow.flip

end
end BiranII.OpenChartOffSupportSeam
