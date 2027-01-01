import BiranIINativeOpenRestrictionExact
import BiranIINativeTwoArmPrincipalQuotientLift

/-! Lift sections through an actual open chart over a fixed affine
base open. The chart is the literal inverse image of that base open,
not a different affine model. The native row is restricted along this
actual immersion and lifted sections are read back on the original X. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open BiranII.NativeOpenRestrictionExact BiranII.NativeTwoArmPrincipalQuotientLift

namespace BiranII.NativeOpenChartPrincipalLift
universe u
set_option autoImplicit false
noncomputable section

theorem native_open_chart_principal_quotient_lift
    {X Y Z : Scheme.{u}} [IsIntegral Z] (j : Z ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Y) (D : Y.Opens) (hRange : j.opensRange = p ⁻¹ᵁ D)
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (U V : Z.Opens) (hCov : U ⊔ V = ⊤)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen (U ⊓ V))
    (eU : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ (S.X₁.restrict j).restrict U.ι)
    (eV : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ (S.X₁.restrict j).restrict V.ι)
    (hD : Function.Surjective (fun z : Γ(S.X₁.restrict j,U) × Γ(S.X₁.restrict j,V) =>
      (S.X₁.restrict j).presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op z.1 -
      (S.X₁.restrict j).presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op z.2))
    (s : Γ(Y,D)) :
    Function.Surjective (S.g.app (p ⁻¹ᵁ (Y.basicOpen s))) := by
  let T := S.map (Scheme.Modules.restrictFunctor j)
  have hT : T.ShortExact := actual_native_open_restriction_shortExact j S hS
  let _ : Mono T.f := hT.mono_f
  let _ : Epi T.g := hT.epi_g
  let q : Z ⟶ Y := j ≫ p
  have ht : q ⁻¹ᵁ D = ⊤ := by
    change (j ≫ p) ⁻¹ᵁ D = ⊤
    rw [Scheme.Hom.comp_preimage, ← hRange, j.preimage_opensRange]
  have hu : U ≤ q ⁻¹ᵁ D := le_top.trans ht.ge
  have hv : V ≤ q ⁻¹ᵁ D := ht.symm ▸ le_top
  have hw : U ⊔ V = q ⁻¹ᵁ D := hCov.trans ht.symm
  have hLift : Function.Surjective (T.g.app (q ⁻¹ᵁ (Y.basicOpen s))) :=
    actual_native_two_arm_principal_quotient_lift q D s T hT.exact U V hu hv hw
      hU hV hW eU eV hD
  have hLt : Function.Surjective (((Scheme.Modules.restrictFunctor j).map S.g).app
      (j ⁻¹ᵁ (p ⁻¹ᵁ (Y.basicOpen s)))) := by
    rw [← Scheme.Hom.comp_preimage]
    exact hLift
  have hsub : p ⁻¹ᵁ (Y.basicOpen s) ≤ j.opensRange :=
    (p.preimage_mono (Y.basicOpen_le s)).trans hRange.ge
  exact actual_native_open_section_lift_readback j S.g _ hsub hLt

end
end BiranII.NativeOpenChartPrincipalLift
