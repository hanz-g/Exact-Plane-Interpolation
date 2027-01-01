import EPIActualNativeFrameTransport

/-! Source frames need only the open where the first Rees mark lies.
This transports the genuine pulled-back vertical factor, through the
actual inverse image of the original marked open immersion. -/
namespace BiranII.VerticalFrameOnMarkedOpenPreimage
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem cofinal_frames_of_native_iso {X : Scheme.{u}} (L M : X.Modules)
    (e : L ≅ M) (hM : HasNativeCofinalFrames M) : HasNativeCofinalFrames L := by
  intro U x hx
  obtain ⟨V,hVU,hV,⟨b⟩⟩ := hM U x hx
  exact ⟨V,hVU,hV,⟨b ≪≫ (restrictFunctor V.ι).mapIso e.symm⟩⟩

theorem vertical_frames_over_original_open_preimage
    {T X Z W : Scheme.{u}} (j : T ⟶ X) (f : X ⟶ Z) (g : W ⟶ Z) [IsOpenImmersion g]
    (jW : T ⟶ W) (h : j ≫ f = jW ≫ g)
    (M : Z.Modules) (N : W.Modules) (e : (pullback g).obj M ≅ N)
    (hN : HasNativeCofinalFrames N) :
    let U : X.Opens := f ⁻¹ᵁ g.opensRange
    ∃ (jU : T ⟶ U.toScheme) (fU : U.toScheme ⟶ W),
      jU ≫ U.ι = j ∧ fU ≫ g = U.ι ≫ f ∧
        HasNativeCofinalFrames ((restrictFunctor U.ι).obj ((pullback f).obj M)) := by
  intro U
  have hU : Set.range j ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    change f (j z) ∈ g.opensRange
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    exact ⟨jW z,rfl⟩
  let jU := IsOpenImmersion.lift U.ι j hU
  have hjU : jU ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hFU : Set.range (U.ι ≫ f) ⊆ Set.range g := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  let fU := IsOpenImmersion.lift g (U.ι ≫ f) hFU
  have hfU : fU ≫ g = U.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  let MN : U.toScheme.Modules := (pullback fU).obj N
  let eU : (restrictFunctor U.ι).obj ((pullback f).obj M) ≅ MN :=
    (restrictFunctorIsoPullback U.ι).app ((pullback f).obj M) ≪≫
      (pullbackComp U.ι f).app M ≪≫ (pullbackCongr hfU.symm).app M ≪≫
      ((pullbackComp fU g).app M).symm ≪≫ (pullback fU).mapIso e
  exact ⟨jU,fU,hjU,hfU,cofinal_frames_of_native_iso _ MN eU
    (pullback_hasNativeCofinalFrames fU N hN)⟩

end
end BiranII.VerticalFrameOnMarkedOpenPreimage
