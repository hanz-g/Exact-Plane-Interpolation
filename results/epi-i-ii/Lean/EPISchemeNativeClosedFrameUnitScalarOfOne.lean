import EPIPaperICriticalNativeUnitPullbackStructural

/-! One native closed frame value equal to 1 determines the value on
all scalar multiples, by the actual module and structure-ring maps. -/
namespace EPISchemeNativeClosedFrameUnitScalarOfOne
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_closed_frame_scalar_of_one {X Z : Scheme.{u}} (i : Z ⟶ X)
    (M : X.Modules) (V : X.Opens)
    (e : (Scheme.Modules.pullback i).obj M ≅ nativeUnit Z)
    (s : Γ(M, V))
    (h : (e.hom.app (i ⁻¹ᵁ V)).hom
      (((pullbackPushforwardAdjunction i).unit.app M).app V s) =
      (1 : Γ(Z, i ⁻¹ᵁ V))) (r : Γ(X, V)) :
    (e.hom.app (i ⁻¹ᵁ V)).hom (((pullbackPushforwardAdjunction i).unit.app M).app V (r • s)) =
      (i.app V).hom r := by
  let A := i ⁻¹ᵁ V
  let Q := (Scheme.Modules.pullback i).obj M
  let η : M ⟶ (Scheme.Modules.pushforward i).obj Q := (pullbackPushforwardAdjunction i).unit.app M
  let α : Γ(M, V) ⟶ Γ(Q, A) := η.app V
  let β : Γ(Q, A) →+ Γ(Z, A) := (e.hom.app A).hom
  let c : Γ(Z, A) := (i.app V).hom r
  have hη : α.hom (r • s) = c • α.hom s :=
    Scheme.Modules.Hom.app_smul (U := V) η r s
  have he : β (c • α.hom s) = c * β (α.hom s) :=
    Scheme.Modules.Hom.app_smul (U := A) e.hom c (α.hom s)
  have h' : β (α.hom s) = 1 := h
  exact (congrArg β hη).trans (he.trans ((congrArg (fun z : Γ(Z, A) => c * z) h').trans
    (mul_one c)))

end
end EPISchemeNativeClosedFrameUnitScalarOfOne
