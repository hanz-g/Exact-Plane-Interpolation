import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! The actual native primitive Picard transport used on the original
DNC selected components. An equality of inverse-image ideals along
the actual maps gives an exact equality of line-bundle classes; the
Cartier pullback condition is proved on the isomorphism side rather
than assumed for the original closed inclusion. -/
namespace BiranII.NativeDncPrimitivePicReadback
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_cartier_pullback_class_via_iso
    {T X Z : Scheme.{u}} (f : T ⟶ Z) (e : T ≅ X)
    (I : Z.IdealSheafData) (J : X.IdealSheafData)
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hEq : I.comap f = J.comap e.hom) :
    LineBundleClass.pullback f (mk hI.toInvertibleSheaf) =
      LineBundleClass.pullback e.hom (mk hJ.toInvertibleSheaf) := by
  let _ : Flat e.hom := inferInstance
  let hJ' : (J.comap e.hom).IsEffectiveCartier := hJ.comap e.hom
  let hI' : (I.comap f).IsEffectiveCartier := hEq.symm ▸ hJ'
  exact (hI.pullback_mk_toInvertibleSheaf hI').trans
    ((mk_toInvertibleSheaf_congr hI' hJ' hEq).trans
      (hJ.pullback_mk_toInvertibleSheaf hJ').symm)

theorem actual_native_cartier_pullback_class_unit
    {T Z : Scheme.{u}} (f : T ⟶ Z) (I : Z.IdealSheafData)
    (hI : I.IsEffectiveCartier)
    (e : (Scheme.Modules.pullback f).obj I.sheaf ≅
      SheafOfModules.unit T.ringCatSheaf) :
    LineBundleClass.pullback f (mk hI.toInvertibleSheaf) = 1 := by
  rw [LineBundleClass.pullback_mk,← LineBundleClass.mk_trivial,LineBundleClass.mk_eq_mk_iff]
  exact ⟨e ≪≫ (InvertibleSheaf.trivialObjIsoUnit T).symm⟩

end
end BiranII.NativeDncPrimitivePicReadback
