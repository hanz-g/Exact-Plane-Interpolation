import EPIActualSiteTensorPureSection

/-! Read the official native tensor congruences on their literal pure
sections. Unlike the type-sensitive rewrite in the first candidate,
use the actual definitional component of the sheafification map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false

namespace EPI.ActualSiteTensorSection
universe u
variable {X : Scheme.{u}}

private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj
private abbrev asP (M : X.Modules) : PMod X := M.val
private abbrev raw (M N : X.Modules) := MonoidalCategory.tensorObj (C := PMod X) (asP M) (asP N)
private abbrev Sh (X : Scheme.{u}) :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
private abbrev eta {X : Scheme.{u}} (P : PresheafOfModules.{u} X.ringCatSheaf.obj) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P

theorem sheafification_map_native_pure_input
    {P Q : PresheafOfModules.{u} X.ringCatSheaf.obj} (f : P ⟶ Q)
    (U : X.Opens) (s : P.obj (op U)) :
    ((Sh X).map f).val.app (op U) ((eta P).app (op U) s) =
      (eta Q).app (op U) (f.app (op U) s) := by
  have h : f ≫ eta Q = eta P ≫ ((Sh X).map f).val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.naturality f
  exact (congrArg (fun k : P ⟶ ((Sh X).obj Q).val => k.app (op U) s) h).symm

theorem pureSection_tensorCongrLeft {M M' N : X.Modules} (e : M ≅ M')
    (U : X.Opens) (s : Γ(M,U)) (t : Γ(N,U)) :
    Scheme.Modules.Hom.app (X := X)
      (TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := N) e).hom U
        (pureSection M N U s t) = pureSection M' N U (e.hom.app U s) t := by
  let f : raw M N ⟶ raw M' N := e.hom.val ▷ asP N
  have hv : f.app (op U) (s ⊗ₜ[Γ(X,U)] t) = (e.hom.app U s) ⊗ₜ[Γ(X,U)] t := rfl
  change ((Sh X).map f).val.app (op U) ((eta (raw M N)).app (op U) (s ⊗ₜ[Γ(X,U)] t)) = _
  exact (sheafification_map_native_pure_input f U (s ⊗ₜ[Γ(X,U)] t)).trans
    (congrArg ((eta (raw M' N)).app (op U)).hom hv)

theorem pureSection_tensorCongrRight {M N N' : X.Modules} (e : N ≅ N')
    (U : X.Opens) (s : Γ(M,U)) (t : Γ(N,U)) :
    Scheme.Modules.Hom.app (X := X)
      (TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := M) e).hom U
        (pureSection M N U s t) = pureSection M N' U s (e.hom.app U t) := by
  let f : raw M N ⟶ raw M N' := asP M ◁ e.hom.val
  have hv : f.app (op U) (s ⊗ₜ[Γ(X,U)] t) = s ⊗ₜ[Γ(X,U)] (e.hom.app U t) := rfl
  change ((Sh X).map f).val.app (op U) ((eta (raw M N)).app (op U) (s ⊗ₜ[Γ(X,U)] t)) = _
  exact (sheafification_map_native_pure_input f U (s ⊗ₜ[Γ(X,U)] t)).trans
    (congrArg ((eta (raw M N')).app (op U)).hom hv)

end EPI.ActualSiteTensorSection
