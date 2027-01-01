import EPIActualIdealAffineComapThin
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Restrict

/-! The actual affine open of a flat affine pullback.  Its coefficient
map is read through the original affine open and the literal inverse
image, so the resulting Spec square is the genuine Cartesian square.
No new affine source or scalar is chosen independently. -/
namespace BiranII.NativeFlatPulledAffineChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

structure FlatPulledAffineChart {T Y : Scheme.{u}} (f : T ⟶ Y) (U : Y.affineOpens) where
  V : T.affineOpens
  preimage_eq : V.val = f ⁻¹ᵁ U.val
  coeff : Γ(Y,U.val) ⟶ Γ(T,V.val)
  coeffFlat : coeff.hom.Flat
  cartesian : IsPullback V.property.fromSpec (Spec.map coeff) f U.property.fromSpec

def nativeFlatPulledAffineChart
    {T Y : Scheme.{u}} (f : T ⟶ Y) [Flat f] [IsAffineHom f]
    (U : Y.affineOpens) : FlatPulledAffineChart f U := by
  let V : T.affineOpens := ⟨f ⁻¹ᵁ U.val,U.property.preimage f⟩
  let d : Spec Γ(T,V.val) ⟶ Spec Γ(Y,U.val) :=
    V.property.isoSpec.inv ≫ (f ∣_ U.val) ≫ U.property.isoSpec.hom
  let c : Γ(Y,U.val) ⟶ Γ(T,V.val) := Spec.preimage d
  have hc : Spec.map c = d := Spec.map_preimage d
  let _ : Flat (f ∣_ U.val) :=
    MorphismProperty.of_isPullback (P := @Flat)
      (isPullback_morphismRestrict f U.val).flip inferInstance
  have hd : Flat d := inferInstanceAs
    (Flat (V.property.isoSpec.inv ≫ (f ∣_ U.val) ≫ U.property.isoSpec.hom))
  have hflat : c.hom.Flat := Flat.SpecMap_iff.mp (hc.symm ▸ hd)
  have H : IsPullback V.property.fromSpec (Spec.map c) f U.property.fromSpec := by
    refine (isPullback_morphismRestrict f U.val).flip.of_iso'
      V.property.isoSpec.symm (.refl _) U.property.isoSpec.symm (.refl _) ?_ ?_ ?_ ?_
    · change V.property.isoSpec.inv ≫ V.val.ι = V.property.fromSpec ≫ 𝟙 T
      rw [V.property.isoSpec_inv_ι,Category.comp_id]
    · change V.property.isoSpec.inv ≫ (f ∣_ U.val) = Spec.map c ≫ U.property.isoSpec.inv
      simp only [hc,d,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
    · change U.property.isoSpec.inv ≫ U.val.ι = U.property.fromSpec ≫ 𝟙 Y
      rw [U.property.isoSpec_inv_ι,Category.comp_id]
  exact ⟨V,rfl,c,hflat,H⟩

/-- The exact original affine ideal is read in Spec global sections.
This is the narrow pinned affine-comap consequence, using the already
verified thin restriction formula rather than restoring Tau's larger
Affine ideal-sheaf file. -/
theorem actual_native_affine_fromSpec_ideal
    {Y : Scheme.{u}} (D : Y.IdealSheafData) (U : Y.affineOpens) :
    D.comap U.property.fromSpec = Scheme.IdealSheafData.ofIdealTop
      ((D.ideal U).map (Scheme.ΓSpecIso Γ(Y,U.val)).inv.hom) := by
  let hU : IsAffineOpen U.val := U.property
  have hCoeff : U.val.topIso.inv ≫ hU.isoSpec.inv.appTop =
      (Scheme.ΓSpecIso Γ(Y,U.val)).inv := by
    rw [hU.isoSpec_inv_appTop,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  change D.comap hU.fromSpec = _
  rw [← hU.isoSpec_inv_ι,Scheme.IdealSheafData.comap_comp,
    EPI.ActualIdealAffineComapThin.actual_native_comap_ι_eq_ofIdealTop D U,
    Scheme.IdealSheafData.comap_ofIdealTop,Ideal.map_map,← CommRingCat.hom_comp]
  exact congrArg (fun r : Γ(Y,U.val) ⟶ Γ(Spec Γ(Y,U.val),⊤) => Scheme.IdealSheafData.ofIdealTop ((D.ideal U).map r.hom)) hCoeff

theorem actual_native_flat_pulled_affine_ideal
    {T Y : Scheme.{u}} (f : T ⟶ Y) (D : Y.IdealSheafData)
    (U : Y.affineOpens) (Q : FlatPulledAffineChart f U) :
    (D.comap f).comap Q.V.property.fromSpec = Scheme.IdealSheafData.ofIdealTop
      (((D.ideal U).map Q.coeff.hom).map (Scheme.ΓSpecIso Γ(T,Q.V.val)).inv.hom) := by
  rw [← Scheme.IdealSheafData.comap_comp,Q.cartesian.w,
    Scheme.IdealSheafData.comap_comp,actual_native_affine_fromSpec_ideal D U,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]

end
end BiranII.NativeFlatPulledAffineChart
