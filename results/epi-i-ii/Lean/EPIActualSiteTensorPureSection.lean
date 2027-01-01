import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

/-! A pure tensor of two sections on the same actual scheme open is
a section of the named native sheaf tensor. Restriction is that of the
actual sheafification unit. This is independent of the existence of
Euler charts and does not reprove the literal open tensor iso. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false

namespace EPI.ActualSiteTensorSection
universe u
variable {X : Scheme.{u}} (M N : X.Modules)

abbrev siteTensor : X.Modules := TauCeti.SheafOfModules.tensorProduct X.sheaf M N

private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj
private abbrev asP (M : X.Modules) : PMod X := M.val
private abbrev raw := MonoidalCategory.tensorObj (C := PMod X) (asP M) (asP N)
private abbrev eta :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (raw M N)

/-- The exact image of the pure tensor under the native sheafification unit. -/
def pureSection (U : X.Opens) (s : Γ(M,U)) (t : Γ(N,U)) : Γ(siteTensor M N,U) :=
  (eta M N).app (op U) (s ⊗ₜ[Γ(X,U)] t)

theorem pureSection_restrict {U V : X.Opens} (f : V ⟶ U) (s : Γ(M,U)) (t : Γ(N,U)) :
    (siteTensor M N).presheaf.map f.op (pureSection M N U s t) =
      pureSection M N V (M.presheaf.map f.op s) (N.presheaf.map f.op t) := by
  let η := eta M N
  have h := PresheafOfModules.naturality_apply η f.op (s ⊗ₜ[Γ(X,U)] t)
  have hmap :
      (raw M N).map f.op (s ⊗ₜ[Γ(X,U)] t) =
        (M.presheaf.map f.op s) ⊗ₜ[Γ(X,V)] (N.presheaf.map f.op t) :=
    PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul f.op s t
  exact h.symm.trans
    (congrArg (fun x : (raw M N).obj (op V) => (η.app (op V)).hom x) hmap)

theorem pureSection_smul_smul (U : X.Opens) (a b : Γ(X,U)) (s : Γ(M,U)) (t : Γ(N,U)) :
    pureSection M N U (a • s) (b • t) = (a * b) • pureSection M N U s t := by
  let η : (Γ(M,U) ⊗[Γ(X,U)] Γ(N,U)) →ₗ[Γ(X,U)] Γ(siteTensor M N,U) :=
    ((eta M N).app (op U)).hom
  have hs : (a • s) ⊗ₜ[Γ(X,U)] (b • t) = (a*b) • (s ⊗ₜ[Γ(X,U)] t) :=
    TensorProduct.smul_tmul_smul a b s t
  exact (congrArg (fun x : Γ(M,U) ⊗[Γ(X,U)] Γ(N,U) => η x) hs).trans
    (η.map_smul (a*b) (s ⊗ₜ[Γ(X,U)] t))

end EPI.ActualSiteTensorSection
