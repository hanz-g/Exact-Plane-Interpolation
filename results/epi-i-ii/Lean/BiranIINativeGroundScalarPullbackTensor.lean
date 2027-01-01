import EPIActualNativePullbackSections
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.LinearAlgebra.TensorProduct.Lift
/-! Actual canonical scalar-extension section map on any open, using
the genuine unit of the native pullback adjunction. Local framed
isomorphisms can be compared to this one map; its pure restriction
readback is the actual finite-cover equalizer comparison. -/
namespace BiranII.NativeGroundScalarPullbackTensor
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of L))]
variable (g : Y ⟶ X) (M : X.Modules)
variable (C : CommSq g (Y ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
  (Spec.map (CommRingCat.ofHom (algebraMap k L))))

def nativeGroundScalarPullSectionLinear (U : X.Opens) :
    let _ : Module k Γ(M,U) := sectionsBaseModule k M U
    let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
      sectionsBaseModule L ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
    let _ : Module k Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
      Module.compHom _ (algebraMap k L)
    Γ(M,U) →ₗ[k] Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) := by
  intro modK modL modK'
  let _ : Module k Γ(M,U) := modK
  let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) := modL
  let _ : Module k Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) := modK'
  let _ : Y.Over (Spec (CommRingCat.of k)) :=
    ⟨(Y ↘ Spec (CommRingCat.of L)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L))⟩
  let _ : g.IsOver (Spec (CommRingCat.of k)) := ⟨C.w⟩
  have hCoef (a : k) : (g.app U).hom ((X.baseRingToStructurePresheaf k).app (op U) a) =
      (Y.baseRingToStructurePresheaf L).app (op (g ⁻¹ᵁ U)) (algebraMap k L a) :=
    (app_baseRingToStructurePresheaf k g U a).trans
      (Y.baseRingToStructurePresheaf_app_algebraMap (R := k) (S := L) rfl (g ⁻¹ᵁ U) a).symm
  exact {
    toFun := actualNativePullSection g M U
    map_add' := fun x y => map_add (((pullbackPushforwardAdjunction g).unit.app M).app U).hom x y
    map_smul' := by
      intro a x
      change actualNativePullSection g M U
        (((X.baseRingToStructurePresheaf k).app (op U) a) • x) =
        ((Y.baseRingToStructurePresheaf L).app (op (g ⁻¹ᵁ U)) (algebraMap k L a)) •
          actualNativePullSection g M U x
      rw [actualNativePullSection_mul,hCoef] }

def nativeGroundScalarPullbackTensorMap (U : X.Opens) :
    let _ : Module k Γ(M,U) := sectionsBaseModule k M U
    let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
      sectionsBaseModule L ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
    L ⊗[k] Γ(M,U) →ₗ[L] Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) := by
  intro modK modL
  let _ : Module k Γ(M,U) := modK
  let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) := modL
  let _ : Module k Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
    Module.compHom _ (algebraMap k L)
  let _ : IsScalarTower k L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
    IsScalarTower.of_compHom k L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U)
  exact (nativeGroundScalarPullSectionLinear g M C U).liftBaseChange L

theorem actual_native_ground_scalar_pullback_tensor_tmul (U : X.Opens)
    (a : L) (s : Γ(M,U)) :
    let _ : Module k Γ(M,U) := sectionsBaseModule k M U
    let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
      sectionsBaseModule L ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
    nativeGroundScalarPullbackTensorMap g M C U (a ⊗ₜ[k] s) =
      a • actualNativePullSection g M U s := by
  intro modK modL
  rfl

theorem actual_native_ground_scalar_pullback_tensor_pure_restrict {U V : X.Opens}
    (i : V ⟶ U) (a : L) (s : Γ(M,U)) :
    let _ : Module k Γ(M,U) := sectionsBaseModule k M U
    let _ : Module k Γ(M,V) := sectionsBaseModule k M V
    let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
      sectionsBaseModule L ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
    let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ V) :=
      sectionsBaseModule L ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ V)
    ((Scheme.Modules.pullback g).obj M).presheaf.map ((Opens.map g.base).map i).op
      (nativeGroundScalarPullbackTensorMap g M C U (a ⊗ₜ[k] s)) =
      nativeGroundScalarPullbackTensorMap g M C V (a ⊗ₜ[k] M.presheaf.map i.op s) := by
  intro modKU modKV modLU modLV
  simp only [actual_native_ground_scalar_pullback_tensor_tmul]
  change ((Scheme.Modules.pullback g).obj M).presheaf.map ((Opens.map g.base).map i).op
      ((Y.baseRingToStructurePresheaf L).app (op (g ⁻¹ᵁ U)) a •
        actualNativePullSection g M U s) =
    (Y.baseRingToStructurePresheaf L).app (op (g ⁻¹ᵁ V)) a •
      actualNativePullSection g M V (M.presheaf.map i.op s)
  rw [presheaf_map_baseRingToStructurePresheaf_smul,actualNativePullSection_restrict]

end
end BiranII.NativeGroundScalarPullbackTensor
