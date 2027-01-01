import BiranIINativeFlatPulledAffineChart
import BiranIINativeBaseWeightedIdealMap
import BiranIIOriginalFirstNativeExceptionalIdealSheaf
/-! The original weighted base ideal's literal own power after the
actual affine flat pullback; and the same exceptional power on the
actual native Rees chart, not a selected new ideal. -/
namespace BiranII.NativeFlatPulledWeightedIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open BiranII.NativeFlatPulledAffineChart BiranII.NativeBaseWeightedIdealMap
open BiranII.OriginalFirstNativeExceptionalIdealSheaf Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_flat_pulled_weighted_base_on_chart
    {T Y : Scheme.{u}} (f : T ⟶ Y) (D K : Y.IdealSheafData) (U : Y.affineOpens)
    (Q : FlatPulledAffineChart f U) (n : ℕ)
    (hK : K.comap U.property.fromSpec =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (D.ideal U)))).ker ^ n) :
    let J := (D.ideal U).map Q.coeff.hom
    (K.comap f).comap Q.V.property.fromSpec =
      ofIdealTop ((J ^ n).map (Scheme.ΓSpecIso Γ(T,Q.V.val)).inv.hom) := by
  intro J
  rw [← comap_comp,Q.cartesian.w,comap_comp,hK]
  exact actual_native_affine_ideal_power_coeff_map Q.coeff.hom (D.ideal U) n

theorem actual_native_weighted_base_chart_exceptional_power
    {T G : Scheme.{u}} (p : G ⟶ T) (K : T.IdealSheafData)
    {B : Type u} [CommRing B] (J : Ideal B)
    (j : Spec (CommRingCat.of B) ⟶ T) (n : ℕ)
    (l : Proj (grade J) ⟶ G)
    (H : IsPullback (Proj.toSpecCoeff (grade J)) l j p)
    (hK : K.comap j = ofIdealTop ((J ^ n).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom)) :
    (K.comap p).comap l = firstNativeExceptionalIdealSheaf J ^ n := by
  let z := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hK' : K.comap j = z.ker ^ n := by
    rw [hK]
    change _ = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker ^ n
    rw [Scheme.Hom.ker_Spec_map]
    change ofIdealTop ((J ^ n).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) =
      ofIdealTop ((RingHom.ker (Ideal.Quotient.mk J)).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) ^ n
    rw [Ideal.mk_ker,← ofIdealTop_pow,← Ideal.map_pow]
  rw [← comap_comp,← H.w,comap_comp,hK',comap_pow]
  rfl

end
end BiranII.NativeFlatPulledWeightedIdeal
