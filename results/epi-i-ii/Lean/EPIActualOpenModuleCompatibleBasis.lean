import EPIActualOpenModuleFrameAmbientBasis
import EPIActualOpenNativeDualTensorEvaluation

/-! A primitive rank-one frame in an actual open restricts to the
same chosen basis section on every smaller actual open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry

namespace EPI.ActualOpenModuleFrame
universe u
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
  (e : (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅
      M.restrict U.ι)

/-- The single ambient section corresponding to the unit of the
given frame on the same actual open scheme. -/
def ambientCompatibleFrameSection : Γ(M,U) :=
  nativeOpenTopLinearEquiv M U ((M.restrict U.ι).unitHomEquivTop e.hom)

private theorem restrictedBasisSection_eq_nativeTop_inv (s : Γ(M,U)) :
    restrictedBasisSection M U s = (nativeOpenTopLinearEquiv M U).symm s := by
  let E := nativeOpenTopLinearEquiv M U
  apply E.injective
  rw [LinearEquiv.apply_symm_apply]
  let i : U ⟶ U.ι ''ᵁ (⊤ : U.toScheme.Opens) := eqToHom U.ι_image_top.symm
  let j : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U := homOfLE (U.ι_image_le ⊤)
  change M.presheaf.map i.op (M.presheaf.map j.op s) = s
  have h : i ≫ j = 𝟙 U := Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,h]
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) s

theorem ambientCompatibleFrameSection_hom :
    frameHom M U (ambientCompatibleFrameSection M U e) = e.hom := by
  let E := nativeOpenTopLinearEquiv M U
  let F := (M.restrict U.ι).unitHomEquivTop
  let s := ambientCompatibleFrameSection M U e
  have h : restrictedBasisSection M U s = F e.hom :=
    (restrictedBasisSection_eq_nativeTop_inv M U s).trans
      (E.symm_apply_apply (F e.hom))
  exact (congrArg F.symm h).trans (F.symm_apply_apply e.hom)

private theorem ambientCompatibleFrameSection_on_image (W : U.toScheme.Opens) :
    ambientBasisSection M U e W =
      M.presheaf.map (homOfLE (U.ι_image_le W)).op (ambientCompatibleFrameSection M U e) := by
  have h := frameHom_app M U (ambientCompatibleFrameSection M U e) W
    (1 : Γ(U.toScheme,W))
  rw [ambientCompatibleFrameSection_hom] at h
  simpa only [ambientBasisSection,map_one,one_smul] using h

/-- The restrictions of the *same* frame section are scalar bases. -/
theorem ambientCompatibleFrameSection_bijective (V : X.Opens) (hV : V ≤ U) :
    Function.Bijective (fun r : Γ(X,V) =>
      r • M.presheaf.map (homOfLE hV).op (ambientCompatibleFrameSection M U e)) := by
  let W := U.ι ⁻¹ᵁ V
  have hIm : U.ι ''ᵁ W = V :=
    (U.ι.image_preimage_eq_opensRange_inf V).trans
      ((congrArg (fun Z : X.Opens => Z ⊓ V) U.opensRange_ι).trans (inf_eq_right.mpr hV))
  let D (Z : X.Opens) : Prop := ∀ hZ : Z ≤ U,
    Function.Bijective (fun r : Γ(X,Z) =>
      r • M.presheaf.map (homOfLE hZ).op (ambientCompatibleFrameSection M U e))
  have hD : D (U.ι ''ᵁ W) := by
    intro hZ
    have hj : homOfLE hZ = homOfLE (U.ι_image_le W) := Subsingleton.elim _ _
    rw [hj,← ambientCompatibleFrameSection_on_image]
    exact ambientBasisSection_bijective M U e W
  exact (show D V from hIm ▸ hD) hV

end EPI.ActualOpenModuleFrame
