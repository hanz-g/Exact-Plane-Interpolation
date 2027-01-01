import EPIActualSiteTensorPureSection
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! The true native line-times-ideal multiplication on raw sections:
a pure tensor s⊗a maps to the actual ideal inclusion a times s,
for arbitrary ideal I and actual module M. No ideal regularity. -/
namespace BiranII.NativeIdealLineMultiplicationRaw
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

def nativeIdealLineMulLinear {X : Scheme.{u}} (I : X.IdealSheafData)
    (M : X.Modules) (U : X.Opens) :
    Γ(M,U) ⊗[Γ(X,U)] Γ(I.sheaf,U) →ₗ[Γ(X,U)] Γ(M,U) := by
  let c : Γ(I.sheaf,U) →ₗ[Γ(X,U)] Γ(X,U) := (I.sheafι.val.app (op U)).hom
  refine TensorProduct.lift (LinearMap.mk₂ Γ(X,U) (fun s a => c a • s) ?_ ?_ ?_ ?_)
  · intro s t a
    exact smul_add (c a) s t
  · intro r s a
    exact smul_comm (c a) r s
  · intro s a b
    rw [map_add,add_smul]
  · intro r s a
    rw [c.map_smul]
    change (r * c a) • s = r • (c a • s)
    exact mul_smul r (c a) s

theorem actual_native_ideal_line_mul_tmul {X : Scheme.{u}} (I : X.IdealSheafData)
    (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) (a : Γ(I.sheaf,U)) :
    nativeIdealLineMulLinear I M U (s ⊗ₜ[Γ(X,U)] a) = (show Γ(X,U) from I.sheafι.app U a) • s := rfl

private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj
abbrev nativeIdealLineRaw {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) :=
  MonoidalCategory.tensorObj (C := PMod X) M.val I.sheaf.val

private theorem actual_native_ideal_line_mul_naturality
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules)
    {U V : X.Opens} (f : V ⟶ U) (s : Γ(M,U)) (a : Γ(I.sheaf,U)) :
    nativeIdealLineMulLinear I M V
        (M.presheaf.map f.op s ⊗ₜ[Γ(X,V)] I.sheaf.presheaf.map f.op a) =
      M.presheaf.map f.op (nativeIdealLineMulLinear I M U (s ⊗ₜ[Γ(X,U)] a)) := by
  have hL := actual_native_ideal_line_mul_tmul I M V (M.presheaf.map f.op s) (I.sheaf.presheaf.map f.op a)
  have hR := congrArg (M.presheaf.map f.op).hom (actual_native_ideal_line_mul_tmul I M U s a)
  refine hL.trans ?_
  refine Eq.trans ?_ hR.symm
  have h := ConcreteCategory.congr_hom (I.sheafι.mapPresheaf.naturality f.op) a
  change I.sheafι.app V (I.sheaf.presheaf.map f.op a) =
    X.presheaf.map f.op (I.sheafι.app U a) at h
  exact (congrArg (fun r : Γ(X,V) => r • M.presheaf.map f.op s) h).trans
    (M.map_smul f (I.sheafι.app U a) s).symm

private def rawApp {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) (U : X.Opensᵒᵖ) :
    (nativeIdealLineRaw I M).obj U ⟶ M.val.obj U := by
  change ModuleCat.of Γ(X,U.unop) (Γ(M,U.unop) ⊗[Γ(X,U.unop)] Γ(I.sheaf,U.unop)) ⟶
    ModuleCat.of Γ(X,U.unop) Γ(M,U.unop)
  exact ModuleCat.ofHom (nativeIdealLineMulLinear I M U.unop)

def nativeIdealLineMulRawArrow {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) :
    nativeIdealLineRaw I M ⟶ M.val where
  app := rawApp I M
  naturality {U V} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s a
    change nativeIdealLineMulLinear I M V.unop
        (M.presheaf.map f s ⊗ₜ[Γ(X,V.unop)] I.sheaf.presheaf.map f a) =
      M.presheaf.map f (nativeIdealLineMulLinear I M U.unop (s ⊗ₜ[Γ(X,U.unop)] a))
    exact actual_native_ideal_line_mul_naturality I M f.unop s a

theorem actual_native_ideal_line_raw_mul_tmul {X : Scheme.{u}} (I : X.IdealSheafData)
    (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) (a : Γ(I.sheaf,U)) :
    (nativeIdealLineMulRawArrow I M).app (op U) (s ⊗ₜ[Γ(X,U)] a) = (show Γ(X,U) from I.sheafι.app U a) • s :=
  actual_native_ideal_line_mul_tmul I M U s a

end
end BiranII.NativeIdealLineMultiplicationRaw
