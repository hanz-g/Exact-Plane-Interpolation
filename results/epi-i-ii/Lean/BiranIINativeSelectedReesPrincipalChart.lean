import BiranIINativeReesPrincipalLocalization

/-! Paste the genuine principal native Rees chart into the original
scheme chart. The base open is the image of the literal coefficient
basic open through the same original selected affine map. -/
namespace BiranII.NativeSelectedReesPrincipalChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open BiranII.NativeFlatReesCanonicalProjection BiranII.NativeReesPrincipalLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_selected_rees_principal_chart
    {X Y : Scheme.{u}} (p : X ⟶ Y) {A : Type u} [CommRing A]
    (J : Ideal A) (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u]
    (l : Proj (grade J) ⟶ X) [IsOpenImmersion l]
    (H : IsPullback (Proj.toSpecCoeff (grade J)) l u p) (g : A) :
    let B := Localization.Away g
    let JB := J.map (algebraMap A B)
    let f : Proj (grade JB) ⟶ Proj (grade J) :=
      Proj.map (nativeFlatReesScalarGradedMap (S := B) J)
        (nativeFlatReesScalarGradedIrrelevant (S := B) J)
    let q : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A B))
    let D := u ''ᵁ PrimeSpectrum.basicOpen g
    IsAffineOpen D ∧ IsPullback (Proj.toSpecCoeff (grade JB)) (f ≫ l) (q ≫ u) p ∧
      IsOpenImmersion (f ≫ l) ∧ Set.range (f ≫ l) = (p ⁻¹ᵁ D : Set ↥X) := by
  intro B JB f q D
  obtain ⟨Hf,hf,_hr⟩ := actual_native_rees_principal_localization J g
  let _ : IsOpenImmersion f := hf
  let _ : IsOpenImmersion q := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))))
    infer_instance
  have Hp : IsPullback (f ≫ l) (Proj.toSpecCoeff (grade JB)) p (q ≫ u) :=
    Hf.paste_horiz H.flip
  let v : Spec (CommRingCat.of B) ⟶ Y := q ≫ u
  let j : Proj (grade JB) ⟶ X := f ≫ l
  let _ : IsOpenImmersion v := inferInstance
  let _ : IsOpenImmersion j := inferInstance
  have hv : v.opensRange = D := by
    change (q ≫ u).opensRange = _
    rw [Scheme.Hom.opensRange_comp]
    have hq : q.opensRange = (PrimeSpectrum.basicOpen g : (Spec (CommRingCat.of A)).Opens) :=
      Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) g
    exact congrArg (fun O : (Spec (CommRingCat.of A)).Opens => u ''ᵁ O) hq
  have hAff : IsAffineOpen D := hv ▸ isAffineOpen_opensRange v
  have hR : j.opensRange = p ⁻¹ᵁ D := by
    calc
      _ = (Hp.isoPullback.inv ≫ j).opensRange :=
        (Scheme.Hom.opensRange_comp_of_isIso Hp.isoPullback.inv j).symm
      _ = (pullback.fst p v).opensRange := by
        apply TopologicalSpace.Opens.ext
        rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange, Hp.isoPullback_inv_fst]
      _ = _ := by rw [Scheme.Hom.opensRange_pullbackFst,hv]
  exact ⟨hAff,Hp.flip,inferInstance,(Scheme.Hom.coe_opensRange j).symm.trans
    (congrArg (fun W : X.Opens => (W : Set ↥X)) hR)⟩

end
end BiranII.NativeSelectedReesPrincipalChart
