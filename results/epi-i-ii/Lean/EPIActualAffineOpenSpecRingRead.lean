import EPIActualAffineOpenIdealEqualityFromSpec

/-! Native ring isomorphism of an affine open given by its actual Spec
arrow. In particular the section lifting a residual denominator has
the correct principal open in the ambient scheme. -/
noncomputable section
namespace EPI.ActualAffineOpenSpecRingRead
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : CommRingCat.{u}} {Y : Scheme.{u}}

private theorem appLE_top_eq_openImmersion_appIso {X Z : Scheme.{u}} (f : X ⟶ Z)
    [IsOpenImmersion f] (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ f ''ᵁ (⊤ : X.Opens)) :
    f.appLE (f ''ᵁ (⊤ : X.Opens)) ⊤ h = (f.appIso (⊤ : X.Opens)).hom := by
  apply (cancel_mono (f.appIso (⊤ : X.Opens)).inv).mp
  rw [Scheme.Hom.appLE_appIso_inv,Iso.hom_inv_id]
  let U := f ''ᵁ (⊤ : X.Opens)
  let j : U ⟶ U :=
    homOfLE ((f.image_mono h).trans
      (f.image_preimage_eq_opensRange_inf U ▸ inf_le_right))
  have hj : j = 𝟙 U := Subsingleton.elim _ _
  change Z.presheaf.map j.op = 𝟙 _
  rw [hj,op_id]
  exact Z.presheaf.map_id (op U)

private theorem actual_appLE_top_isIso (a : Spec R ⟶ Y) [IsOpenImmersion a]
    (U : Y.Opens) (hU : a.opensRange = U)
    (h : (⊤ : (Spec R).Opens) ≤ a ⁻¹ᵁ U) : IsIso (a.appLE U ⊤ h) := by
  have hEq : U = a ''ᵁ (⊤ : (Spec R).Opens) := hU.symm.trans (a.image_top_eq_opensRange).symm
  clear hU
  subst U
  rw [appLE_top_eq_openImmersion_appIso a h]
  infer_instance

def actualAffineOpenSpecRead (a : Spec R ⟶ Y) [IsOpenImmersion a]
    (U : Y.Opens) (hU : a.opensRange = U)
    (h : (⊤ : (Spec R).Opens) ≤ a ⁻¹ᵁ U) : Γ(Y,U) ≃+* R := by
  let _ : IsIso (a.appLE U ⊤ h) := actual_appLE_top_isIso a U hU h
  let q : Γ(Y,U) ⟶ R := a.appLE U ⊤ h ≫ (Scheme.ΓSpecIso R).hom
  exact RingEquiv.ofBijective q.hom (ConcreteCategory.bijective_of_isIso q)

theorem actual_affine_open_Spec_read_apply (a : Spec R ⟶ Y) [IsOpenImmersion a]
    (U : Y.Opens) (hU : a.opensRange = U)
    (h : (⊤ : (Spec R).Opens) ≤ a ⁻¹ᵁ U) (s : Γ(Y,U)) :
    actualAffineOpenSpecRead a U hU h s = (Scheme.ΓSpecIso R).hom (a.appLE U ⊤ h s) := rfl

theorem actual_affine_open_Spec_read_basicOpen (a : Spec R ⟶ Y) [IsOpenImmersion a]
    (U : Y.Opens) (hU : a.opensRange = U)
    (h : (⊤ : (Spec R).Opens) ≤ a ⁻¹ᵁ U) (s : Γ(Y,U)) :
    a ⁻¹ᵁ Y.basicOpen s = PrimeSpectrum.basicOpen (actualAffineOpenSpecRead a U hU h s) := by
  have hE := Scheme.basicOpen_appLE a (⊤ : (Spec R).Opens) U h s
  exact (hE.trans (top_inf_eq _)).symm.trans
    ((basicOpen_eq_of_affine' (a.appLE U ⊤ h s)).trans
      (congrArg PrimeSpectrum.basicOpen (actual_affine_open_Spec_read_apply a U hU h s).symm))

theorem actual_affine_open_lift_Spec_residual (a : Spec R ⟶ Y) [IsOpenImmersion a]
    (U : Y.Opens) (hU : a.opensRange = U)
    (h : (⊤ : (Spec R).Opens) ≤ a ⁻¹ᵁ U) (d : R) :
    ∃ s : Γ(Y,U), actualAffineOpenSpecRead a U hU h s = d ∧
      ∀ z : Spec (CommRingCat.of (Localization.Away d)),
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away d))) ≫ a) z ∈ Y.basicOpen s := by
  let e := actualAffineOpenSpecRead a U hU h
  let s := e.symm d
  let l : Spec (CommRingCat.of (Localization.Away d)) ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away d)))
  let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := R) d
  refine ⟨s,e.apply_symm_apply d,?_⟩
  intro z
  have hm₀ : l z ∈ l.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩
  have hm : l z ∈ PrimeSpectrum.basicOpen d :=
    (Scheme.Hom.opensRange_localizationAway (R := R) d).le hm₀
  change l z ∈ a ⁻¹ᵁ Y.basicOpen s
  exact (actual_affine_open_Spec_read_basicOpen a U hU h s).ge
    ((congrArg PrimeSpectrum.basicOpen (e.apply_symm_apply d)).ge hm)

end EPI.ActualAffineOpenSpecRingRead
