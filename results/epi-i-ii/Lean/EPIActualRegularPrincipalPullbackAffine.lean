import BiranIISecondClosedFiberAffineIdealReadback

/-! Reading inverse-image ideals on true smaller affine opens, with only the affine chart
readback. No IdealSheaf.Pullback or Affineness closure added. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.SecondClosedFiberAffineIdealReadback
open scoped AlgebraicGeometry

namespace EPI.ActualRegularPrincipalPullback
universe u

theorem actual_ideal_comap_on_smaller_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.val ≤ f ⁻¹ᵁ U.val) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U.val V.val h).hom := by
  let R := Γ(X,V.val)
  let E := Scheme.ΓSpecIso R
  let B := Spec R
  let _ : IsAffine B := by dsimp only [B]; infer_instance
  let φ := f.appLE U.val V.val h
  let J := I.comap f
  have hf : Spec.map φ ≫ U.property.fromSpec = V.property.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f U.property V.property h
  have h₁ : J.comap V.property.fromSpec =
      ofIdealTop (((I.ideal U).map φ.hom).map E.inv.hom) := by
    rw [← comap_comp,← hf]
    exact actual_affine_ideal_coeff_pullback I U.property φ
  have h₂ : J.comap V.property.fromSpec = ofIdealTop ((J.ideal V).map E.inv.hom) := by
    have h₂' : J.comap (Spec.map (𝟙 R) ≫ V.property.fromSpec) =
        ofIdealTop (((J.ideal V).map (CommRingCat.Hom.hom (𝟙 R))).map E.inv.hom) :=
      actual_affine_ideal_coeff_pullback J V.property (𝟙 R)
    have hi : Spec.map (𝟙 R) ≫ V.property.fromSpec = V.property.fromSpec :=
      (congrArg (fun g : Spec R ⟶ Spec R => g ≫ V.property.fromSpec)
        (Spec.map_id R)).trans (Category.id_comp V.property.fromSpec)
    have hHom : CommRingCat.Hom.hom (𝟙 R) = RingHom.id R :=
      CommRingCat.hom_id
    have hm : (J.ideal V).map (CommRingCat.Hom.hom (𝟙 R)) = J.ideal V :=
      (congrArg (fun f : R →+* R => (J.ideal V).map f) hHom).trans
        (Ideal.map_id (J.ideal V))
    exact (congrArg (fun g : Spec R ⟶ X => J.comap g) hi).symm.trans
      (h₂'.trans (congrArg (fun N : Ideal R => ofIdealTop (N.map E.inv.hom)) hm))
  have h₄ : (J.ideal V).map E.inv.hom = ((I.ideal U).map φ.hom).map E.inv.hom :=
    (equivOfIsAffine (X := B)).symm.injective (h₂.symm.trans h₁)
  let e := E.inv.hom
  have hb : Function.Bijective e := ConcreteCategory.bijective_of_isIso E.inv
  exact (Ideal.comap_map_of_bijective e hb).symm.trans
    ((congrArg (Ideal.comap e) h₄).trans (Ideal.comap_map_of_bijective e hb))

theorem actual_principal_ideal_comap_on_smaller_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.affineOpens) (V : X.affineOpens)
    (h : V.val ≤ f ⁻¹ᵁ U.val) (a : Γ(Y,U.val))
    (ha : I.ideal U = Ideal.span (Set.singleton a)) :
    (I.comap f).ideal V = Ideal.span (Set.singleton (f.appLE U.val V.val h a)) := by
  let φ := f.appLE U.val V.val h
  exact (actual_ideal_comap_on_smaller_affine f I U V h).trans
    ((congrArg (Ideal.map φ.hom) ha).trans
      ((Ideal.map_span φ.hom _).trans
        (congrArg Ideal.span (Set.image_singleton (f := φ.hom) (a := a)))))

/-- If the image principal ideal is already known to be Cartier, the
actual image of a generator is regular. No flatness is involved. -/
theorem regular_of_regular_mem_principal {R : Type u} [CommRing R] {a b : R}
    (hb : IsRegular b) (h : b ∈ Ideal.span (Set.singleton a)) : IsRegular a := by
  have h' : b ∈ Ideal.span ({a} : Set R) := h
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp h'
  apply (Commute.isRegular_iff (fun r => mul_comm a r)).mpr
  intro x y hxy
  apply hb.left
  exact (congrArg (fun z => z*x) hc).symm.trans
    ((mul_assoc c a x).trans
      ((congrArg (fun z => c*z) hxy).trans
        ((mul_assoc c a y).symm.trans (congrArg (fun z => z*y) hc))))

end EPI.ActualRegularPrincipalPullback
