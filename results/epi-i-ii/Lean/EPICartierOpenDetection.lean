import EPIPunctureExtension
import EPIActualNativeFrameTransport
import EPIActualOpenModuleCompatibleBasis
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-! Sections of an actual line bundle are detected away from a Cartier
divisor, even on a nonreduced scheme. No integrality assumption. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {U V D : X.Opens} {M : X.Modules}

abbrev cut (M : X.Modules) (i : V ≤ U) := M.presheaf.map (homOfLE i).op

theorem cut_chain (i : V ≤ U) (j : D ≤ V) (s : Γ(M,U)) :
    cut M j (cut M i s) = cut M (j.trans i) s := by
  change (M.presheaf.map (homOfLE i).op ≫ M.presheaf.map (homOfLE j).op) s = _
  rw [← Functor.map_comp]
  rfl

theorem punctured (hM : HasNativeCofinalFrames M) {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (i : V ≤ U) (j : U ⊓ I.support.compl ≤ V) :
    Function.Injective (cut M i) := by
  intro s t e
  apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
  intro p hp
  obtain ⟨W,l,z,⟨a⟩⟩ := hM U p hp
  obtain ⟨B,k,w,x,hx,g⟩ := hI.exists_eq_span_singleton_le W z
  let m := k.trans l
  let n := X.basicOpen_le x
  have r : X.basicOpen x ≤ V := by
    apply le_trans _ j
    refine le_inf (n.trans m) ?_
    intro q hq b
    have o := I.supportSet_subset_zeroLocus B b
    rw [X.zeroLocus_def,Set.mem_iInter₂] at o
    exact o x (g.symm ▸ Ideal.subset_span (Set.mem_singleton _)) hq
  refine ⟨B.val,m,w,?_⟩
  have e' : cut M n (cut M m s) = cut M n (cut M m t) := by
    have v := congrArg (fun y : Γ(M,V) => cut M r y) e
    dsimp only at v
    rw [cut_chain,cut_chain] at v ⊢
    exact v
  obtain ⟨u,hu⟩ := (ambientCompatibleFrameSection_bijective M W a B.val k).surjective
    (cut M m s)
  obtain ⟨v,hv⟩ := (ambientCompatibleFrameSection_bijective M W a B.val k).surjective
    (cut M m t)
  let f := ambientCompatibleFrameSection M W a
  have val (c : Γ(X,B.val)) :
      cut M n (c • cut M k f) = restr n c • cut M (n.trans k) f :=
    (M.map_smul (homOfLE n) c _).trans (congrArg (_ • ·) (cut_chain k n f))
  change u • cut M k f = _ at hu
  change v • cut M k f = _ at hv
  rw [← hu,← hv,val,val] at e'
  have t' := (ambientCompatibleFrameSection_bijective M W a _ (n.trans k)).injective e'
  let _ := B.property.isLocalization_basicOpen x
  have uv := inject (show IsLeftRegular x from hx) Γ(X,X.basicOpen x) t'
  change cut M m s = cut M m t
  rw [← hu,← hv,uv]

end
end EPI.Incidence.Coble.Hartogs
