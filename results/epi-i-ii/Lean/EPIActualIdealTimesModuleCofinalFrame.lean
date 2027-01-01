import EPIActualIdealTimesModuleRegularFrame
import EPIActualNativeFrameTransport

/-! Cofinal framing of the actual ideal-times-module product, with the
same supplied regular principal affine atlas and the same native factor. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPI.SchemeActualIdealTimesModule EPI.ActualOpenModuleFrame EPI.ActualIdealTimesRegularFrame
open scoped AlgebraicGeometry

namespace EPI.ActualNativeFrameTransport
universe u

private theorem regular_principal_ideal_restrict_affine {X : Scheme.{u}}
    (I : X.IdealSheafData) {U V : X.affineOpens} (hVU : V.val ≤ U.val)
    (a : Γ(X,U.val)) (ha : IsSMulRegular Γ(X,U.val) a)
    (h : I.ideal U = Ideal.span (Set.singleton a)) :
    let c := X.presheaf.map (homOfLE hVU).op a
    IsSMulRegular Γ(X,V.val) c ∧ I.ideal V = Ideal.span (Set.singleton c) := by
  let f := 𝟙 X
  have e : V.val ≤ f ⁻¹ᵁ U.val := hVU
  let q := f.appLE U.val V.val e
  let _ := q.hom.toAlgebra
  have : Module.Flat Γ(X,U.val) Γ(X,V.val) := f.flat_appLE U.property V.property e
  have hc : q a = X.presheaf.map (homOfLE hVU).op a := rfl
  refine ⟨?_,?_⟩
  · rw [← hc]
    simpa only [RingHom.algebraMap_toAlgebra] using ha.of_flat (S := Γ(X,V.val))
  · let r := X.presheaf.map (homOfLE hVU).op
    exact (I.map_ideal hVU).symm.trans
      ((congrArg (Ideal.map r.hom) h).trans
        ((Ideal.map_span r.hom _).trans
          (congrArg Ideal.span (Set.image_singleton (f := r.hom) (a := a)))))

theorem idealTimes_hasNativeCofinalFrames {X : Scheme.{u}} (I : X.IdealSheafData)
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (hI : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ a : Γ(X,U.val),
      IsRegular a ∧ I.ideal U = Ideal.span (Set.singleton a)) :
    HasNativeCofinalFrames (show X.Modules from (idealTimesModule I M).toSheafOfModules) := by
  intro T x hx
  obtain ⟨U,hU,a,ha,hP⟩ := hI x
  obtain ⟨W,hW,hxW,⟨e⟩⟩ := hM (T ⊓ U.val) x ⟨hx,hU⟩
  obtain ⟨V,hVa,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset hxW
  let V' : X.affineOpens := ⟨V,hVa⟩
  let hVU : V'.val ≤ U.val := hVW.trans (hW.trans inf_le_right)
  let c := X.presheaf.map (homOfLE hVU).op a
  obtain ⟨hc,hcP⟩ := regular_principal_ideal_restrict_affine I hVU a ha.left hP
  let E := restrictNativeFrame M (homOfLE hVW) e
  obtain ⟨t,_,ht⟩ := exists_actualIdealTimesModule_regular_frame I M V' c hc hcP E
  exact ⟨V,hVW.trans (hW.trans inf_le_left),hxV,
    ⟨frameIso (show X.Modules from (idealTimesModule I M).toSheafOfModules) V t ht⟩⟩

end EPI.ActualNativeFrameTransport
