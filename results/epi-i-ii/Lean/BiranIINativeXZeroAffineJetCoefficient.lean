import EPIPaperICriticalProjectiveX0WeightFrame

/-! The same actual X0 chart homogeneous coefficient on an affine
marked jet quotient, with its actual Scheme ΓSpec arrow and original
polynomial dehomogenization. -/
namespace BiranII.NativeXZeroAffineJetCoefficient
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_XZero_affine_preimage_top
    (k : Type u) [CommRing k] {C : Type u} [CommRing C]
    (h : MvPolynomial (Fin 2) k →+* C) :
    (⊤ : (Spec (CommRingCat.of C)).Opens) ≤
      (Spec.map (CommRingCat.ofHom h) ≫ xZeroParameterization k) ⁻¹ᵁ XZeroOpen k := by
  have hU : (xZeroParameterization k) ⁻¹ᵁ XZeroOpen k = ⊤ :=
    le_antisymm le_top (top_le_xZeroParameterization_preimage k)
  rw [Scheme.Hom.comp_preimage,hU,Scheme.Hom.preimage_top]

theorem actual_XZero_affine_jet_coefficient
    (k : Type u) [CommRing k] {C : Type u} [CommRing C]
    (h : MvPolynomial (Fin 2) k →+* C) {d : ℕ} (F : planeGrading k d) :
    (Spec.map (CommRingCat.ofHom h) ≫ xZeroParameterization k).appLE
      (XZeroOpen k) ⊤ (actual_XZero_affine_preimage_top k h) (xZeroScalar k F) =
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv
        (h (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val)) := by
  let q := Spec.map (CommRingCat.ofHom h)
  let j := xZeroParameterization k
  let U := XZeroOpen k
  have hq : (⊤ : (Spec (CommRingCat.of C)).Opens) ≤ q ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]
  have hApp : (j.appLE U ⊤ (top_le_xZeroParameterization_preimage k)) ≫
      q.appLE ⊤ ⊤ hq = (q ≫ j).appLE U ⊤ (actual_XZero_affine_preimage_top k h) :=
    Scheme.Hom.appLE_comp_appLE q j U ⊤ ⊤ (top_le_xZeroParameterization_preimage k) hq
  have hTop : q.appLE ⊤ ⊤ hq = q.appTop := by
    exact q.appLE_eq_app
  have hNat := (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom h)).symm
  change (q ≫ j).appLE U ⊤ (actual_XZero_affine_preimage_top k h) (xZeroScalar k F) = _
  rw [← hApp,CommRingCat.comp_apply,xZeroParameterization_appLE_true_frame_coefficient,hTop]
  exact congrArg (fun a : CommRingCat.of (MvPolynomial (Fin 2) k) ⟶ Γ(Spec (CommRingCat.of C),⊤) =>
    a (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val)) hNat

end
end BiranII.NativeXZeroAffineJetCoefficient
