import EPISchemeNativeCoverFrameCocycleMap

/-! The actual global map obtained from equal frame cocycles has
the inverse obtained from the same frames in reverse. The only
descent check is equality of two actual native morphisms on the
given cover; the existing two calls to glueNative are not rebuilt. -/
noncomputable section
namespace EPI.SchemeNativeCoverFrameCocycle
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {X : Scheme.{u}} {ι : Type v} {C : ι → X.Opens} {M N : X.Modules}

private theorem native_hom_ext_on_subopens
    (cover : (⨆ i, C i) = ⊤) (f g : M ⟶ N)
    (h : ∀ i (V : X.Opens), V ≤ C i → ∀ s : Γ(M,V), f.app V s = g.app V s) : f = g := by
  refine Scheme.Modules.hom_ext f g fun U => ?_
  ext s
  let V (i : ι) := U ⊓ C i
  let j (i : ι) : V i ⟶ U := homOfLE inf_le_left
  have hCov : U ≤ ⨆ i, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cover.ge (Opens.mem_top x))
    exact Opens.mem_iSup.mpr ⟨i,⟨hx,hi⟩⟩
  let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf, N.isSheaf⟩
  change f.app U s = g.app U s
  refine S.eq_of_locally_eq' V U j hCov _ _ fun i => ?_
  have hf : f.app (V i) (M.presheaf.map (j i).op s) =
      N.presheaf.map (j i).op (f.app U s) :=
    ConcreteCategory.congr_hom (f.mapPresheaf.naturality (j i).op) s
  have hg : g.app (V i) (M.presheaf.map (j i).op s) =
      N.presheaf.map (j i).op (g.app U s) :=
    ConcreteCategory.congr_hom (g.mapPresheaf.naturality (j i).op) s
  exact hf.symm.trans ((h i (V i) inf_le_right (M.presheaf.map (j i).op s)).trans hg)

variable (F : NativeCoverFrames C M) (G : NativeCoverFrames C N)

private theorem reverseTransitions (H : SameNativeFrameTransitions F G) :
    SameNativeFrameTransitions G F := by
  intro i j
  obtain ⟨r,hM,hN⟩ := H i j
  exact ⟨r,hN,hM⟩

private theorem frameComparison_composite (cover : (⨆ i, C i) = ⊤)
    (H : SameNativeFrameTransitions F G) :
    globalFrameComparison F G cover H ≫ globalFrameComparison G F cover (reverseTransitions F G H) =
      𝟙 M := by
  let f := globalFrameComparison F G cover H
  let g := globalFrameComparison G F cover (reverseTransitions F G H)
  apply native_hom_ext_on_subopens cover
  intro i V hi s
  let e := F.linearEquiv i V hi
  let r := e.symm s
  have hs : s = r • F.on i V hi := (e.apply_symm_apply s).symm
  have hf : f.app V (r • F.on i V hi) = r • G.on i V hi :=
    globalFrameComparison_on_chart F G cover H i V hi r
  have hg : g.app V (r • G.on i V hi) = r • F.on i V hi :=
    globalFrameComparison_on_chart G F cover (reverseTransitions F G H) i V hi r
  change g.app V (f.app V s) = s
  exact (congrArg (fun t : Γ(M,V) => g.app V (f.app V t)) hs).trans
    ((congrArg (g.app V).hom hf).trans (hg.trans hs.symm))

def globalFrameIso (cover : (⨆ i, C i) = ⊤) (H : SameNativeFrameTransitions F G) : M ≅ N where
  hom := globalFrameComparison F G cover H
  inv := globalFrameComparison G F cover (reverseTransitions F G H)
  hom_inv_id := frameComparison_composite F G cover H
  inv_hom_id := frameComparison_composite G F cover (reverseTransitions F G H)

theorem globalFrameIso_on_chart (cover : (⨆ i, C i) = ⊤)
    (H : SameNativeFrameTransitions F G) (i : ι) (V : X.Opens) (hV : V ≤ C i) (r : Γ(X,V)) :
    (globalFrameIso F G cover H).hom.app V (r • F.on i V hV) = r • G.on i V hV :=
  globalFrameComparison_on_chart F G cover H i V hV r

end EPI.SchemeNativeCoverFrameCocycle
