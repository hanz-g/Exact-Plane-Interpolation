import EPIActualLiteralOpenTensorTopPureValue
import EPIActualSiteTensorPureUnitTransport

/-! Actual named tensor with an arbitrary second module: a genuine open
frame of the first factor parametrizes *all* tensor sections on the
same open. This is the local projection-formula input. It does not
require cofinal frames on the second module. -/
namespace BiranII.NativeProjectionPureFrame
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualLiteralOpenTensorChain BiranII.LiteralOpenTensorRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem unit_inverse_pure {X : Scheme.{u}} (N : X.Modules)
    (U : X.Opens) (m : Γ(N,U)) :
    Scheme.Modules.Hom.app (X := X) (TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf N).inv U m =
      pureSection (O X) N U (1 : Γ(X,U)) m := by
  let e : siteTensor (O X) N ≅ N := TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf N
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app U)).injective
  have h₁ : e.hom.app U (e.inv.app U m) = m :=
    congrArg (fun q : N ⟶ N => q.app U m) e.inv_hom_id
  exact h₁.trans ((pureSection_tensorUnitIsoLeft N U 1 m).trans (one_smul _ m)).symm

theorem actual_native_pure_frame_section_bijective
    {X : Scheme.{u}} (U : X.Opens) (T N : X.Modules)
    (e : O U.toScheme ≅ T.restrict U.ι) :
    Function.Bijective (fun m : Γ(N,U) =>
      pureSection T N U (ambientCompatibleFrameSection T U e) m) := by
  let Z := U.toScheme
  let R := T.restrict U.ι
  let S := N.restrict U.ι
  let P := siteTensor T N
  let a : siteTensor (O Z) S ≅ S := TauCeti.SheafOfModules.tensorProductUnitIsoLeft Z.sheaf S
  let b : siteTensor (O Z) S ≅ siteTensor R S :=
    TauCeti.SheafOfModules.tensorProductCongrLeft Z.sheaf (N := S) e
  let c : P.restrict U.ι ≅ siteTensor R S := actualLiteralOpenRestrictTensorIso U T N
  let E := nativeOpenTopLinearEquiv N U
  let F := nativeOpenTopLinearEquiv P U
  let q : Γ(N,U) → Γ(P,U) := fun m =>
    F (c.inv.app ⊤ (b.hom.app ⊤ (a.inv.app ⊤ (E.symm m))))
  have hq : Function.Bijective q :=
    F.bijective.comp ((ConcreteCategory.bijective_of_isIso (c.inv.app ⊤)).comp
      ((ConcreteCategory.bijective_of_isIso (b.hom.app ⊤)).comp
        ((ConcreteCategory.bijective_of_isIso (a.inv.app ⊤)).comp E.symm.bijective)))
  have h : q = fun m : Γ(N,U) => pureSection T N U
      (ambientCompatibleFrameSection T U e) m := by
    funext m
    let m₀ := E.symm m
    let r₀ : Γ(R,⊤) := e.hom.app ⊤ (1 : Γ(Z,⊤))
    have ha : a.inv.app ⊤ m₀ = pureSection (O Z) S ⊤ (1 : Γ(Z,⊤)) m₀ :=
      unit_inverse_pure S ⊤ m₀
    have hb : b.hom.app ⊤ (a.inv.app ⊤ m₀) = pureSection R S ⊤ r₀ m₀ :=
      (congrArg (b.hom.app ⊤).hom ha).trans
        (pureSection_tensorCongrLeft e ⊤ (1 : Γ(Z,⊤)) m₀)
    change F (c.inv.app ⊤ (b.hom.app ⊤ (a.inv.app ⊤ m₀))) = _
    refine (congrArg (fun z => F (c.inv.app ⊤ z)) hb).trans ?_
    refine (actual_literal_open_tensor_inverse_pure_at_top U T N r₀ m₀).trans ?_
    have hr : nativeOpenTopLinearEquiv T U r₀ = ambientCompatibleFrameSection T U e := rfl
    exact congrArg₂ (pureSection T N U) hr (E.apply_symm_apply m)
  exact h ▸ hq

end
end BiranII.NativeProjectionPureFrame
