import EPIActualOpenModuleCompatibleBasis

/-! Restrict the same actual native rank-one frame to a smaller open,
including its actual ambient top generator and all further restrictions. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open EPI.ActualOpenModuleFrame

namespace BiranII.NativeSubopenFrameIso
universe u
set_option autoImplicit false
noncomputable section
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
  (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)

theorem native_frame_top_bijective :
    Function.Bijective (fun r : Γ(X,U) => r • ambientCompatibleFrameSection M U e) := by
  let s := ambientCompatibleFrameSection M U e
  have h : (homOfLE (le_rfl : U ≤ U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  have hId : M.presheaf.map (homOfLE (le_rfl : U ≤ U)).op s = s :=
    (congrArg (fun f : op U ⟶ op U => M.presheaf.map f s) h).trans
      (ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) s)
  have hb := ambientCompatibleFrameSection_bijective M U e U le_rfl
  change Function.Bijective (fun r : Γ(X,U) => r • M.presheaf.map
    (homOfLE (le_rfl : U ≤ U)).op s) at hb
  rw [hId] at hb
  exact hb

def native_restricted_frame_iso (V : X.Opens) (hV : V ≤ U) :
    SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι := by
  let s := ambientCompatibleFrameSection M U e
  let t := M.presheaf.map (homOfLE hV).op s
  apply frameIso M V t
  intro W hW
  have he : M.presheaf.map (homOfLE hW).op t =
      M.presheaf.map (homOfLE (hW.trans hV)).op s := by
    change M.presheaf.map (homOfLE hW).op (M.presheaf.map (homOfLE hV).op s) = _
    have hc : homOfLE hW ≫ homOfLE hV = homOfLE (hW.trans hV) := Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom
      (M.presheaf.map_comp (homOfLE hV).op (homOfLE hW).op) s).symm.trans
      (congrArg (fun j : W ⟶ U => M.presheaf.map j.op s) hc)
  rw [he]
  exact ambientCompatibleFrameSection_bijective M U e W (hW.trans hV)

end
end BiranII.NativeSubopenFrameIso
