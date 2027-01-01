import EPIActualLiteralOpenTensorChain
import EPIActualLiteralOpenSheafificationUnit
import EPIActualSiteTensorPureFrameTransport

/-! The two middle factors of the *actual* literal-open tensor
comparison on a pure section. The literal presheaf tensorator is the
identity on pure values; the genuine sheafification comparison takes
the sheafification unit to its real restriction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualLiteralOpenSheafificationUnit
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false

namespace EPI.ActualLiteralOpenTensorChain
universe u
variable {X : Scheme.{u}} (U : X.Opens)

private abbrev Raw (M N : X.Modules) :=
  MonoidalCategory.tensorObj (C := PresheafOfModulesOfCommRing.{u} X.sheaf.obj)
    (M.val : PresheafOfModulesOfCommRing X.sheaf.obj)
    (N.val : PresheafOfModulesOfCommRing X.sheaf.obj)
private abbrev eta {Y : Scheme.{u}} (P : PresheafOfModules.{u} Y.ringCatSheaf.obj) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P
private abbrev mu (M N : X.Modules) :
    Raw ((plain U).obj M) ((plain U).obj N) ⟶ (pushRaw U).obj (Raw M N) :=
  (Functor.Monoidal.μIso (pushRaw U) M.val N.val).hom

/-- On the exact ambient image of the literal subopen (V). -/
theorem actual_middle_tensor_inverse_pure_section (M N : X.Modules)
    (V : U.toScheme.Opens) (s : Γ((plain U).obj M,V)) (t : Γ((plain U).obj N,V)) :
    (sheafificationIso U M N).inv.val.app (op V)
      ((presheafTensorIso U M N).inv.val.app (op V)
        (pureSection ((plain U).obj M) ((plain U).obj N) V s t)) =
    (show Γ((plain U).obj (siteTensor M N),V) from
      pureSection M N (U.ι ''ᵁ V) s t) := by
  let F := (pushRaw U).obj (Raw M N)
  let z : F.obj (op V) := s ⊗ₜ[Γ(X,U.ι ''ᵁ V)] t
  have hm : (mu U M N).app (op V) (s ⊗ₜ[Γ(U.toScheme,V)] t) = z := rfl
  have hp :
      (presheafTensorIso U M N).inv.val.app (op V)
        (pureSection ((plain U).obj M) ((plain U).obj N) V s t) = (eta F).app (op V) z := by
    exact (sheafification_map_native_pure_input (mu U M N) V (s ⊗ₜ[Γ(U.toScheme,V)] t)).trans
      (congrArg ((eta F).app (op V)).hom hm)
  have hv :
      (sheafificationIso U M N).inv.val.app (op V) ((eta F).app (op V) z) =
        (show Γ((plain U).obj (siteTensor M N),V) from pureSection M N (U.ι ''ᵁ V) s t) :=
    congrArg (fun g : F ⟶ ((plain U).obj (siteTensor M N)).val => g.app (op V) z)
      (actual_open_pushforward_sheafification_inverse_comp_unit U (Raw M N))
  exact (congrArg ((sheafificationIso U M N).inv.val.app (op V)).hom hp).trans hv

end EPI.ActualLiteralOpenTensorChain
