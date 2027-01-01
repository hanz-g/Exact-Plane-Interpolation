import EPIPaperISexticOriginalCobleDVRSecondOriginalGlobalReesGlue

/-! Public coefficient form of actual native first-affine restriction composition: needed to keep every hC native row ancestry under smaller physical affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev res {U V : (Y K v).affineOpens} (h : V≤U) := originalCobleDVRSecondAffineRestriction K v h

theorem original_Coble_DVR_second_affine_restriction_comp
    {U V W : (Y K v).affineOpens} (hVU : V ≤ U) (hWV : W ≤ V) :
    res K v hVU ≫ res K v hWV = res K v (hWV.trans hVU) := by
  have e : (homOfLE (show V.val ≤ U.val from hVU)).op ≫
      (homOfLE (show W.val ≤ V.val from hWV)).op =
        (homOfLE (show W.val ≤ U.val from hWV.trans hVU)).op := Subsingleton.elim _ _
  exact ((Y K v).presheaf.map_comp _ _).symm.trans
    (congrArg (fun f : op U.val ⟶ op W.val => (Y K v).presheaf.map f) e)

theorem original_Coble_DVR_second_affine_restriction_comp_apply
    {U V W : (Y K v).affineOpens} (hVU : V ≤ U) (hWV : W ≤ V)
    (s : Γ(Y K v,U.val)) :
    res K v hWV (res K v hVU s)=res K v (hWV.trans hVU) s :=
  congrArg (fun e : Γ(Y K v,U.val) ⟶ Γ(Y K v,W.val) => e s)
    (original_Coble_DVR_second_affine_restriction_comp K v hVU hWV)
end EPIPaperISexticProj.E0AlgebraicSpecialization
