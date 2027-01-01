import BiranIINativeBaseWeightedIdealTwoCuts
import BiranIIOriginalFirstNativeExceptionalIdealSheaf

/-! The horizontal weighted exceptional ideal on the SAME actual
selected Rees chart is forced by the total base pullback and the
base weighted ideal equality. No separate horizontal chart choice,
nor a second cut proof of the old horizontal power, is required. -/
namespace BiranII.NativeHorizontalPowerFromBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open Scheme.IdealSheafData BiranII.OriginalFirstNativeExceptionalIdealSheaf
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_horizontal_power_from_same_base_chart
    {A : Type u} [CommRing A] (J : Ideal A) (n : ℕ) {X Y : Scheme.{u}}
    (p : X ⟶ Y) (H : X.IdealSheafData) (K : Y.IdealSheafData)
    (j : Spec (CommRingCat.of A) ⟶ Y) (l : Proj (grade J) ⟶ X)
    (hC : IsPullback (Proj.toSpecCoeff (R := A) (grade J)) l j p)
    (hH : H = K.comap p)
    (hK : K.comap j = ofIdealTop ((J ^ n).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)) :
    H.comap l = firstNativeExceptionalIdealSheaf J ^ n := by
  let k := (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker
  have hker : k = ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) := by
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker = _
    rw [Scheme.Hom.ker_Spec_map]
    change ofIdealTop (((Ideal.Quotient.mk J).ker).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) = _
    rw [Ideal.mk_ker]
  have hPow : K.comap j = k ^ n := by
    rw [hK,hker,← ofIdealTop_pow,← Ideal.map_pow]
  calc
    H.comap l = K.comap (l ≫ p) := by rw [hH,comap_comp]
    _ = K.comap (Proj.toSpecCoeff (R := A) (grade J) ≫ j) :=
      congrArg (fun a => K.comap a) hC.w.symm
    _ = (K.comap j).comap (Proj.toSpecCoeff (R := A) (grade J)) := comap_comp _ _ _
    _ = firstNativeExceptionalIdealSheaf J ^ n := by
      simp only [hPow,comap_pow,firstNativeExceptionalIdealSheaf,k]

end
end BiranII.NativeHorizontalPowerFromBase
