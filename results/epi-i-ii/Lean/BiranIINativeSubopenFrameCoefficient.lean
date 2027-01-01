import EPIActualOpenModuleCompatibleBasis

/-! The coframe of the one genuine native line frame on an affine arm
is linear on every subopen and commutes with literal restriction. -/
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry

namespace BiranII.NativeSubopenFrameCoefficient
universe u
set_option autoImplicit false
noncomputable section
variable {X : Scheme.{u}}

def nativeSubopenBasis (M : X.Modules) (U : X.Opens)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)
    (V : X.Opens) (hV : V ≤ U) : Γ(X,V) ≃ₗ[Γ(X,V)] Γ(M,V) :=
  LinearEquiv.ofBijective
    { toFun := fun r => r • M.presheaf.map (homOfLE hV).op
        (ambientCompatibleFrameSection M U e)
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun _ _ => mul_smul _ _ _ }
    (ambientCompatibleFrameSection_bijective M U e V hV)

theorem native_subopen_frame_restrict_coefficient
    (M : X.Modules) (U : X.Opens)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)
    (V W : X.Opens) (hV : V ≤ U) (h : W ≤ V) (s : Γ(M,V)) :
    (nativeSubopenBasis M U e W (h.trans hV)).symm
        (M.presheaf.map (homOfLE h).op s) =
      X.presheaf.map (homOfLE h).op ((nativeSubopenBasis M U e V hV).symm s) := by
  let j : W ⟶ V := homOfLE h
  let iV : V ⟶ U := homOfLE hV
  let iW : W ⟶ U := homOfLE (h.trans hV)
  let sU : Γ(M,U) := ambientCompatibleFrameSection M U e
  let sV : Γ(M,V) := M.presheaf.map iV.op sU
  let sW : Γ(M,W) := M.presheaf.map iW.op sU
  let bV := nativeSubopenBasis M U e V hV
  let bW := nativeSubopenBasis M U e W (h.trans hV)
  let r : Γ(X,V) := bV.symm s
  have hFrame : M.presheaf.map j.op sV = sW := by
    change M.presheaf.map j.op (M.presheaf.map iV.op sU) = M.presheaf.map iW.op sU
    have hcomp : j ≫ iV = iW := Subsingleton.elim _ _
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,hcomp]
  have hCoef : r • sV = s := bV.apply_symm_apply s
  apply bW.injective
  change bW (bW.symm (M.presheaf.map j.op s)) = X.presheaf.map j.op r • sW
  rw [bW.apply_symm_apply, ← hFrame, ← M.map_smul j r sV, hCoef]

end
end BiranII.NativeSubopenFrameCoefficient
