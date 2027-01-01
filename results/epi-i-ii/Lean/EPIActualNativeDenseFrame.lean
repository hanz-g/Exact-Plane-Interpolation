import EPINativeSectionNaturality
import EPIActualOpenModuleCompatibleBasis
import EPIActualNativeNamedDualTensorIso
import Mathlib.AlgebraicGeometry.Properties

/-! Detection of a native morphism into a cofinally framed module by one
actual basis value on a nonempty open of an integral scheme. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry

namespace EPI.ActualNativeDenseFrame
universe u
variable {X : Scheme.{u}} [IsIntegral X]

/-- The framed module inherits restriction injectivity into a nonempty
intersection, not merely after passing to a rational function. -/
theorem restriction_injective_to_dense_open (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (U V : X.Opens) (hU : (U : Set X).Nonempty) :
    Function.Injective (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  classical
  intro s t hst
  let D := V ⊓ U
  let l : D ⟶ V := homOfLE inf_le_left
  have hLoc (x : V) : ∃ (W : X.Opens) (j : W ⟶ V), x.val ∈ W ∧
      M.presheaf.map j.op s = M.presheaf.map j.op t := by
    obtain ⟨W,hWV,hxW,⟨e⟩⟩ := hM V x.val x.property
    let j : W ⟶ V := homOfLE hWV
    let E := W ⊓ U
    let i : E ⟶ W := homOfLE inf_le_left
    let k : E ⟶ D := homOfLE (inf_le_inf_right U hWV)
    have hji : i ≫ j = k ≫ l := Subsingleton.elim _ _
    have hRes :
        M.presheaf.map i.op (M.presheaf.map j.op s) =
          M.presheaf.map i.op (M.presheaf.map j.op t) :=
      (EPI.NativeSectionNaturality.restrict_comp M i j s).trans
        ((congrArg (fun n : E ⟶ V => M.presheaf.map n.op s) hji).trans
        ((EPI.NativeSectionNaturality.restrict_comp M k l s).symm.trans
        ((congrArg (M.presheaf.map k.op).hom hst).trans
        ((EPI.NativeSectionNaturality.restrict_comp M k l t).trans
        ((congrArg (fun n : E ⟶ V => M.presheaf.map n.op t) hji.symm).trans
          (EPI.NativeSectionNaturality.restrict_comp M i j t).symm)))))
    have hE : (E : Set X).Nonempty :=
      nonempty_preirreducible_inter W.isOpen U.isOpen ⟨x.val,hxW⟩ hU
    let _ : Nonempty E := hE.to_subtype
    let z := ambientCompatibleFrameSection M W e
    obtain ⟨a,ha⟩ := (ambientCompatibleFrameSection_bijective M W e W le_rfl).surjective
      (M.presheaf.map j.op s)
    obtain ⟨b,hb⟩ := (ambientCompatibleFrameSection_bijective M W e W le_rfl).surjective
      (M.presheaf.map j.op t)
    let zW := M.presheaf.map (homOfLE (le_rfl : W ≤ W)).op z
    let zE := M.presheaf.map i.op z
    have hz : M.presheaf.map i.op zW = zE :=
      (EPI.NativeSectionNaturality.restrict_comp M i (homOfLE le_rfl) z).trans
        (congrArg (fun n : E ⟶ W => M.presheaf.map n.op z) (Subsingleton.elim _ _))
    have hRead (c : Γ(X,W)) :
        M.presheaf.map i.op (c • zW) = X.presheaf.map i.op c • zE :=
      (M.map_smul i c zW).trans (congrArg (fun w : Γ(M,E) => X.presheaf.map i.op c • w) hz)
    have hEq : X.presheaf.map i.op a • zE = X.presheaf.map i.op b • zE :=
      (hRead a).symm.trans ((congrArg (M.presheaf.map i.op).hom ha).trans
        (hRes.trans ((congrArg (M.presheaf.map i.op).hom hb).symm.trans (hRead b))))
    have hab : a = b := map_injective_of_isIntegral X i
      ((ambientCompatibleFrameSection_bijective M W e E inf_le_left).injective hEq)
    exact ⟨W,j,hxW,ha.symm.trans ((congrArg (fun c : Γ(X,W) => c • zW) hab).trans hb)⟩
  choose W j hx he using hLoc
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  exact F.eq_of_locally_eq' W V j (fun x hx' => Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩) s t he

/-- A native morphism vanishes globally if its value on the same
chosen source basis vanishes on one nonempty open. -/
theorem native_hom_zero_of_frame_value {A B : X.Modules} (hB : HasNativeCofinalFrames B)
    (U : X.Opens) (hU : (U : Set X).Nonempty)
    (eA : (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅ A.restrict U.ι)
    (a : A ⟶ B) (h : a.app U (ambientCompatibleFrameSection A U eA) = 0) :
    a = 0 := by
  refine Scheme.Modules.hom_ext a 0 fun V => ?_
  ext s
  rw [Scheme.Modules.Hom.zero_app]
  change a.app V s = 0
  let D := V ⊓ U
  let i : D ⟶ U := homOfLE inf_le_right
  let j : D ⟶ V := homOfLE inf_le_left
  let z := ambientCompatibleFrameSection A U eA
  let zD := A.presheaf.map i.op z
  have hz : a.app D zD = 0 :=
    (ConcreteCategory.congr_hom (a.mapPresheaf.naturality i.op) z).trans
      ((congrArg (B.presheaf.map i.op).hom h).trans (map_zero _))
  obtain ⟨r,hr⟩ := (ambientCompatibleFrameSection_bijective A U eA D inf_le_right).surjective
    (A.presheaf.map j.op s)
  apply restriction_injective_to_dense_open B hB U V hU
  have hh : B.presheaf.map j.op (a.app V s) = 0 :=
    (ConcreteCategory.congr_hom (a.mapPresheaf.naturality j.op) s).symm.trans
      ((congrArg (a.app D).hom hr.symm).trans
        ((a.app_smul r zD).trans ((congrArg (fun w : Γ(B,D) => r • w) hz).trans (smul_zero _))))
  exact hh.trans ((B.presheaf.map j.op).hom.map_zero).symm

end EPI.ActualNativeDenseFrame
