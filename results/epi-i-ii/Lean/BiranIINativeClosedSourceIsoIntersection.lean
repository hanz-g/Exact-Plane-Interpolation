import EPINativeClosedSubschemeTransport
import BiranIIClosedComponentIntersectionIdeal

/-! The actual local intersection ideal on the isomorphic vertical
component is exactly the named sum subscheme in the ambient selected
central fibre. Both inclusion arrows are retained, not merely its points. -/
namespace BiranII.NativeClosedSourceIsoIntersection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.ClosedComponentIntersectionIdeal
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_closed_source_iso_intersection
    {X B : Scheme.{u}} (I J : X.IdealSheafData) (eB : B ≅ J.subscheme)
    (K : B.IdealSheafData)
    (hK : K = I.comap (eB.hom ≫ J.subschemeι)) :
    ∃ eR : K.subscheme ≅ (I ⊔ J).subscheme,
      eR.hom ≫ (I ⊔ J).subschemeι = K.subschemeι ≫ eB.hom ≫ J.subschemeι ∧
      K.subschemeι ≫ eB.hom =
        eR.hom ≫ Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right) := by
  let uB : B ⟶ X := eB.hom ≫ J.subschemeι
  let k := K.subschemeι
  let K' := I.comap uB
  let ρ : K.subscheme ≅ K'.subscheme :=
    eqToIso (congrArg (fun L : B.IdealSheafData => L.subscheme) hK)
  let θ : K.subscheme ≅ pullback uB I.subschemeι := ρ ≪≫ I.comapIso uB
  let rI := θ.hom ≫ pullback.snd uB I.subschemeι
  have hk : θ.hom ≫ pullback.fst uB I.subschemeι = k := by
    change (ρ.hom ≫ (I.comapIso uB).hom) ≫ pullback.fst uB I.subschemeι = _
    rw [Category.assoc,I.comapIso_hom_fst uB]
    exact EPI.NativeClosedSubschemeTransport.sameIdeal_subschemeι hK
  have HP : IsPullback k rI uB I.subschemeι :=
    (IsPullback.of_hasPullback uB I.subschemeι).of_iso' θ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [hk,Iso.refl_hom,Category.comp_id]) (Category.comp_id rI).symm
      (by simp only [Iso.refl_hom,Category.id_comp,Category.comp_id])
      (by simp only [Iso.refl_hom,Category.id_comp,Category.comp_id])
  let _ : IsClosedImmersion uB := inferInstanceAs (IsClosedImmersion (eB.hom ≫ J.subschemeι))
  let d := k ≫ uB
  have hu : uB.ker = J :=
    (Scheme.Hom.ker_comp_of_isIso eB.hom J.subschemeι).trans (Scheme.IdealSheafData.ker_subschemeι J)
  have hD : d.ker = (I ⊔ J).subschemeι.ker := by
    change (k ≫ uB).ker = (I ⊔ J).subschemeι.ker
    rw [closed_pullback_intersection_ker_eq_sup uB I.subschemeι k rI HP,hu,
      Scheme.IdealSheafData.ker_subschemeι,Scheme.IdealSheafData.ker_subschemeι,sup_comm]
  let e := IsClosedImmersion.lift (I ⊔ J).subschemeι d hD.ge
  have he : e ≫ (I ⊔ J).subschemeι = d :=
    IsClosedImmersion.lift_fac (I ⊔ J).subschemeι d hD.ge
  let _ : IsClosedImmersion d := inferInstanceAs (IsClosedImmersion (k ≫ uB))
  let _ : IsIso e := IsClosedImmersion.isIso_of_ker_eq d (I ⊔ J).subschemeι e he hD
  refine ⟨asIso e,he,?_⟩
  apply (cancel_mono J.subschemeι).mp
  rw [Category.assoc,Category.assoc,Scheme.IdealSheafData.inclusion_subschemeι]
  exact he.symm

end
end BiranII.NativeClosedSourceIsoIntersection
