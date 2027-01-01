import BiranIINativeOpenChartPrincipalLift
import BiranIINativeTwoArmLineIso
namespace BiranII.NativeTwoArmLineData
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

open BiranII.NativeTwoArmLineIso BiranII.NativeOpenChartPrincipalLift

set_option linter.dupNamespace false in
/-- Data for the literal two arms of a given native line, without an
ambient scheme, exact row or open-chart telescope. -/
structure NativeTwoArmLineData {Z : Scheme.{u}} (N : Z.Modules) where
  U : Z.Opens
  V : Z.Opens
  cov : U ⊔ V = ⊤
  affU : IsAffineOpen U
  affV : IsAffineOpen V
  affW : IsAffineOpen (U ⊓ V)
  eU : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ N.restrict U.ι
  eV : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ N.restrict V.ι
  diff : Function.Surjective (fun z : Γ(N,U) × Γ(N,V) =>
    N.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op z.1 -
    N.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op z.2)

theorem native_open_chart_principal_lift_of_data
    {X Y Z : Scheme.{u}} [IsIntegral Z] (j : Z ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Y) (D : Y.Opens) (hRange : j.opensRange = p ⁻¹ᵁ D)
    (S : ShortComplex X.Modules) (hS : S.ShortExact) (N : Z.Modules)
    (e : S.X₁.restrict j ≅ N) (P : NativeTwoArmLineData N) (s : Γ(Y,D)) :
    Function.Surjective (S.g.app (p ⁻¹ᵁ Y.basicOpen s)) := by
  let M := S.X₁.restrict j
  obtain ⟨U,V,hCov,hU,hV,hW,qU,qV,hN⟩ := P
  let eU : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι :=
    native_frame_from_module_iso e U qU
  let eV : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι :=
    native_frame_from_module_iso e V qV
  have hM := native_signed_difference_of_module_iso e U V hN
  exact native_open_chart_principal_quotient_lift j p D hRange S hS U V hCov hU hV hW eU eV hM s

end
end BiranII.NativeTwoArmLineData
