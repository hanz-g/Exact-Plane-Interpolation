import EPISchemeNativeCoverFrameCocycleMap
import EPIActualNativeLinearHomGlobalSections
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! From the actual local coefficient frame transition on a covering
family of original opens, glue actual local linear-Hom coefficients.
The theorem does not supply or assume a substitute geometric cover. -/
noncomputable section
namespace EPI.ActualNativeFramedHomCoefficientGluing
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem coefficient_frame_at_top {X : Scheme.{u}} {ι : Type u}
    {C : ι → X.Opens} {M : X.Modules} (F : NativeCoverFrames C M) (i : ι) :
    F.on i (C i) le_rfl = F.frame i := by
  let j : C i ⟶ C i := homOfLE le_rfl
  have hj : j = 𝟙 (C i) := Subsingleton.elim _ _
  change M.presheaf.map j.op (F.frame i) = F.frame i
  rw [hj,op_id]
  exact ConcreteCategory.congr_hom (M.presheaf.map_id _) (F.frame i)

abbrev ActualNativeFrameCoefficientCompatibility {X : Scheme.{u}} {ι : Type u}
    {C : ι → X.Opens} {M : X.Modules} (F : NativeCoverFrames C M)
    (c : ∀ i, Γ(X,C i)) : Prop :=
  ∀ i j, ∃ r : Γ(X,C i ⊓ C j),
    F.on j (C i ⊓ C j) inf_le_right = r • F.on i (C i ⊓ C j) inf_le_left ∧
    X.presheaf.map (homOfLE (inf_le_left : C i ⊓ C j ≤ C i)).op (c i) =
      r * X.presheaf.map (homOfLE (inf_le_right : C i ⊓ C j ≤ C j)).op (c j)

theorem existsUnique_native_section_with_compatible_frame_coefficients
    {X : Scheme.{u}} {ι : Type u} {C : ι → X.Opens} {M : X.Modules}
    (F : NativeCoverFrames C M) (hC : (⨆ i, C i) = ⊤)
    (c : ∀ i, Γ(X,C i)) (h : ActualNativeFrameCoefficientCompatibility F c) :
    ∃! s : Γ(M,⊤), ∀ i, M.presheaf.map (C i).leTop.op s = c i • F.frame i := by
  let t (i : ι) : Γ(M,C i) := c i • F.frame i
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  refine G.existsUnique_gluing' C ⊤ (fun i => (C i).leTop) hC.ge t ?_
  intro i j
  let V := C i ⊓ C j
  let l : V ⟶ C i := homOfLE inf_le_left
  let k : V ⟶ C j := homOfLE inf_le_right
  obtain ⟨r,hr,hc⟩ := h i j
  change M.presheaf.map l.op (c i • F.frame i) =
    M.presheaf.map k.op (c j • F.frame j)
  rw [Scheme.Modules.map_smul M,Scheme.Modules.map_smul M]
  change (X.presheaf.map l.op (c i)) • F.on i V inf_le_left =
    (X.presheaf.map k.op (c j)) • F.on j V inf_le_right
  rw [hr,← mul_smul,← mul_comm r,← hc]

theorem exists_native_Hom_with_compatible_frame_coefficients
    {X : Scheme.{u}} {ι : Type u} {C : ι → X.Opens} (A B : X.Modules)
    (F : NativeCoverFrames C (nativeLinearHomModuleSheaf A B))
    (hC : (⨆ i, C i) = ⊤) (c : ∀ i, Γ(X,C i))
    (h : ActualNativeFrameCoefficientCompatibility F c) :
    ∃ m : A ⟶ B, ∀ i, (restrictFunctor (C i).ι).map m =
      nativeLinearHomModuleSectionsEquiv A B (C i) (c i • F.frame i) := by
  obtain ⟨s,hs,_⟩ := existsUnique_native_section_with_compatible_frame_coefficients F hC c h
  let e := nativeGlobalLinearHomSectionsEquiv A B
  let m := e.symm s
  refine ⟨m,fun i => ?_⟩
  have he : e m = s := e.apply_symm_apply s
  exact (nativeGlobalLinearHomSectionsEquiv_restrict A B m (C i)).symm.trans
    (congrArg (nativeLinearHomModuleSectionsEquiv A B (C i))
      ((congrArg ((nativeLinearHomModuleSheaf A B).presheaf.map (C i).leTop.op).hom he).trans (hs i)))

theorem native_Hom_frame_coefficients_zero_if_Hom_vanishes
    {X : Scheme.{u}} {ι : Type u} {C : ι → X.Opens} (A B : X.Modules)
    (F : NativeCoverFrames C (nativeLinearHomModuleSheaf A B))
    (hC : (⨆ i, C i) = ⊤) (c : ∀ i, Γ(X,C i))
    (h : ActualNativeFrameCoefficientCompatibility F c)
    (hzero : ∀ m : A ⟶ B, m = 0) (i : ι) : c i = 0 := by
  obtain ⟨m,hm⟩ := exists_native_Hom_with_compatible_frame_coefficients A B F hC c h
  have hm0 := hm i
  rw [hzero m,Functor.map_zero] at hm0
  have hs : (c i) • F.frame i = 0 := hm0.symm
  apply (F.basis i (C i) le_rfl).injective
  change c i • F.on i (C i) le_rfl = (0 : Γ(X,C i)) • F.on i (C i) le_rfl
  rw [coefficient_frame_at_top F i,hs,zero_smul]

end EPI.ActualNativeFramedHomCoefficientGluing
