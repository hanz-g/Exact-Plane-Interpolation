import BiranIIOriginalFirstCenterChartRees
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The true affine range of the selected product chart. Its coordinate
equivalence is the open immersion's appIso followed by ΓSpecIso.
It reads the same restricted center and the original parameter on the base,
without any hypothesis about the global blowup. -/
namespace BiranII.OriginalFirstCenterAffineRange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstCenterChartRees
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))

def originalFirstCenterAffineRange :
    (pullback π (originalParameterProjection k)).affineOpens := by
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let _ : IsOpenImmersion j := actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  exact ⟨j ''ᵁ (⊤ : (Spec (CommRingCat.of (Polynomial A))).Opens),
    (isAffineOpen_top (Spec (CommRingCat.of (Polynomial A)))).image_of_isOpenImmersion j⟩

def originalFirstCenterRangeCoefficients :
    Γ(pullback π (originalParameterProjection k), (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val) ≃+*
      Polynomial A := by
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let _ : IsOpenImmersion j := actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  exact (j.appIso ⊤).commRingCatIsoToRingEquiv.trans
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).commRingCatIsoToRingEquiv

def originalFirstCenterRangeTau :
    Γ(pullback π (originalParameterProjection k), (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val) :=
  (pullback.snd π (originalParameterProjection k)).appLE
    (⊤ : (Spec (CommRingCat.of (Polynomial k))).Opens) (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val
    (le_top.trans (Scheme.Hom.preimage_top (pullback.snd π (originalParameterProjection k))).ge)
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom (Polynomial.X : Polynomial k))

theorem actual_first_center_affine_range_is_opensRange :
    (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val =
      (let _ : IsOpenImmersion (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) :=
        actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
       (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)).opensRange) := by
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let _ : IsOpenImmersion j := actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  change j ''ᵁ (⊤ : (Spec (CommRingCat.of (Polynomial A))).Opens) = j.opensRange
  exact j.image_top_eq_opensRange

theorem actual_first_center_range_fromSpec :
    Spec.map (CommRingCat.ofHom (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).toRingHom) ≫
      (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).property.fromSpec =
        originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv) := by
  let W := Spec (CommRingCat.of (Polynomial A))
  let T := pullback π (originalParameterProjection k)
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let _ : IsOpenImmersion j := actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  let U := originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)
  let c : Γ(T, U.val) ⟶ Γ(W, ⊤) := (j.appIso (⊤ : W.Opens)).hom
  let e := Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))
  have hPre : (⊤ : W.Opens) ≤ j ⁻¹ᵁ U.val := (j.preimage_image_eq (⊤ : W.Opens)).ge
  have hc : c = j.appLE U.val ⊤ hPre := j.appIso_hom' (⊤ : W.Opens)
  have hC : Spec.map c ≫ U.property.fromSpec = (isAffineOpen_top W).fromSpec ≫ j :=
    (congrArg (fun f : Γ(T, U.val) ⟶ Γ(W, ⊤) => Spec.map f ≫ U.property.fromSpec) hc).trans
      (IsAffineOpen.SpecMap_appLE_fromSpec j U.property (isAffineOpen_top W) hPre)
  have hTop : (isAffineOpen_top W).fromSpec = Spec.map e.inv :=
    (IsAffineOpen.fromSpec_top (X := W)).trans (Scheme.isoSpec_Spec_inv _)
  have he : Spec.map e.hom ≫ Spec.map e.inv = 𝟙 W := by
    rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id]
  change Spec.map (c ≫ e.hom) ≫ U.property.fromSpec = j
  calc
    _ = Spec.map e.hom ≫ (Spec.map c ≫ U.property.fromSpec) := by
      rw [Spec.map_comp, Category.assoc]
    _ = Spec.map e.hom ≫ (Spec.map e.inv ≫ j) :=
      congrArg (fun f : Spec Γ(W, ⊤) ⟶ T => Spec.map e.hom ≫ f)
        (hC.trans (congrArg (fun f : Spec Γ(W, ⊤) ⟶ W => f ≫ j) hTop))
    _ = j := by rw [← Category.assoc, he, Category.id_comp]

theorem actual_first_center_range_ideal_readback
    (I : (pullback π (originalParameterProjection k)).IdealSheafData) :
    (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))).map
      (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).toRingHom =
      originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I) := by
  let W := Spec (CommRingCat.of (Polynomial A))
  let U := originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let _ : IsOpenImmersion j := actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  let V : W.affineOpens := ⟨⊤, isAffineOpen_top W⟩
  let c := (j.appIso (⊤ : W.Opens)).commRingCatIsoToRingEquiv
  let e := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).commRingCatIsoToRingEquiv
  let K := I.ideal U
  have hK : (I.comap j).ideal V = K.map c.toRingHom :=
    (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I j V).trans
      (Ideal.comap_symm (I := K) c)
  change K.map (e.toRingHom.comp c.toRingHom) = ((I.comap j).ideal V).map e.toRingHom
  exact (Ideal.map_map (I := K) c.toRingHom e.toRingHom).symm.trans
    (congrArg (Ideal.map e.toRingHom) hK.symm)

theorem actual_first_center_range_tau_readback :
    (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)) (originalFirstCenterRangeTau (v := v) (π := π) (hv := hv)) =
      (Polynomial.X : Polynomial A) := by
  let W := Spec (CommRingCat.of (Polynomial A))
  let P := Spec (CommRingCat.of (Polynomial k))
  let T := pullback π (originalParameterProjection k)
  let U := originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let _ : IsOpenImmersion j := actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  let q : T ⟶ P := pullback.snd π (originalParameterProjection k)
  let eK := Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))
  let eA := Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))
  let f := CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k A))
  let c : Γ(T, U.val) ⟶ Γ(W, ⊤) := (j.appIso (⊤ : W.Opens)).hom
  have hj : (⊤ : W.Opens) ≤ j ⁻¹ᵁ U.val := (j.preimage_image_eq (⊤ : W.Opens)).ge
  have hu : U.val ≤ q ⁻¹ᵁ (⊤ : P.Opens) := le_top.trans (Scheme.Hom.preimage_top q).ge
  have ht : (⊤ : W.Opens) ≤ (j ≫ q) ⁻¹ᵁ (⊤ : P.Opens) := (Scheme.Hom.preimage_top (j ≫ q)).ge
  let a : Γ(P, ⊤) ⟶ Γ(T, U.val) := q.appLE ⊤ U.val hu
  have hc : c = j.appLE U.val ⊤ hj := j.appIso_hom' (⊤ : W.Opens)
  have hcomp : a ≫ c = (j ≫ q).appTop := by
    have h₁ : a ≫ c = a ≫ j.appLE U.val ⊤ hj :=
      congrArg (fun g : Γ(T, U.val) ⟶ Γ(W, ⊤) => a ≫ g) hc
    have h₂ : a ≫ j.appLE U.val ⊤ hj = (j ≫ q).appLE (⊤ : P.Opens) (⊤ : W.Opens) ht :=
      Scheme.Hom.appLE_comp_appLE j q ⊤ U.val ⊤ hu hj
    have h₃ : (j ≫ q).appLE (⊤ : P.Opens) (⊤ : W.Opens) ht = (j ≫ q).appTop :=
      (j ≫ q).appLE_eq_app
    exact Eq.trans (Eq.trans h₁ h₂) h₃
  have hChart : j ≫ q = Spec.map f := by
    dsimp only [j, q, originalSurfaceAffineParameterMap]
    exact pullback.lift_snd _ _ _
  have hnat : (j ≫ q).appTop ≫ eA.hom = eK.hom ≫ f := by
    rw [hChart]
    exact Scheme.ΓSpecIso_naturality f
  have hAll : (a ≫ c) ≫ eA.hom = eK.hom ≫ f :=
    (congrArg (· ≫ eA.hom) hcomp).trans hnat
  have hX : eK.hom.hom (eK.inv.hom (Polynomial.X : Polynomial k)) = Polynomial.X :=
    congrArg (fun g : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of (Polynomial k) =>
      g.hom (Polynomial.X : Polynomial k)) eK.inv_hom_id
  change ((a ≫ c) ≫ eA.hom).hom (eK.inv.hom (Polynomial.X : Polynomial k)) = _
  exact (congrArg (fun g : Γ(P, ⊤) ⟶ CommRingCat.of (Polynomial A) =>
    g.hom (eK.inv.hom (Polynomial.X : Polynomial k))) hAll).trans
      ((congrArg f.hom hX).trans (Polynomial.map_X (algebraMap k A)))

end
end BiranII.OriginalFirstCenterAffineRange
