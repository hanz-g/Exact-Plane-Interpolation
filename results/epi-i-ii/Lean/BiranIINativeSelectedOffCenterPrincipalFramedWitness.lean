import BiranIINativeSelectedOffCenterLocalLift

/-! Retain the actual affine preimage and actual smaller frame already constructed in the original off-center section-lift proof. Same E and every principal coefficient, not an alternative affine open. -/
namespace BiranII.NativeSelectedOffCenterPrincipalFramedWitness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPI.ActualOpenDualFrame
open BiranII.NativeIntegralAffineQuotient BiranII.NativeSubopenFrameIso
open BiranII.SecondReesPhysicalCutCoverCore
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_selected_off_center_principal_framed_witness
    {X Y : Scheme.{u}} [IsIntegral X] (p : X ⟶ Y)
    (W : Y.Opens) (off : W.toScheme ⟶ X)
    (hOff : IsPullback (𝟙 W.toScheme) off W.ι p)
    (C : ShortComplex X.Modules) (hC : C.ShortExact)
    (hM : HasNativeCofinalFrames C.X₁)
    (y : Y) (hy : y ∈ W) :
    ∃ E : Y.Opens, IsAffineOpen E ∧ y ∈ E ∧
      ∀ s : Γ(Y,E),
        let B := p ⁻¹ᵁ Y.basicOpen s
        IsAffineOpen B ∧
          Nonempty (SheafOfModules.unit B.toScheme.ringCatSheaf ≅ C.X₁.restrict B.ι) ∧
          Function.Surjective (C.g.app B) := by
  let _ : IsOpenImmersion off :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hOff
      (inferInstanceAs (IsOpenImmersion W.ι))
  let z : W.toScheme := ⟨y,hy⟩
  obtain ⟨U,_,hz,⟨e⟩⟩ := hM ⊤ (off z) (Opens.mem_top _)
  let V := W.ι ''ᵁ (off ⁻¹ᵁ U)
  have hyV : y ∈ V := by
    change W.ι z ∈ W.ι ''ᵁ (off ⁻¹ᵁ U)
    exact (W.ι.apply_mem_image_iff).mpr (show z ∈ off ⁻¹ᵁ U from hz)
  obtain ⟨E',hE,hyE,hEV⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hyV
  let E : Y.Opens := E'
  have hEW : E ≤ W := hEV.trans (W.ι_image_le (off ⁻¹ᵁ U))
  let k : E.toScheme ⟶ W.toScheme := Y.homOfLE hEW
  let j : E.toScheme ⟶ X := k ≫ off
  let _ : IsOpenImmersion j := inferInstance
  have h₀ : IsPullback (𝟙 E.toScheme) k k (𝟙 W.toScheme) := IsPullback.of_id_fst
  have H : IsPullback (𝟙 E.toScheme) j E.ι p := by
    have hp := h₀.paste_vert hOff
    have hk : k ≫ W.ι = E.ι := Scheme.homOfLE_ι Y hEW
    simpa only [hk] using hp
  let F := p ⁻¹ᵁ E
  have hR : Set.range j = (F : Set ↥X) := by
    change Set.range j = p ⁻¹' (E : Set ↥Y)
    simpa only [E.range_ι] using physical_cut_chart_range H.flip
  have hFU : F ≤ U := by
    intro t ht
    have htr : t ∈ Set.range j := hR.symm ▸ ht
    obtain ⟨v,rfl⟩ := htr
    have he : W.ι (k v) ∈ V := by
      have hq : W.ι (k v) = E.ι v := congrArg (fun (f : E.toScheme ⟶ Y) => f v)
        (Scheme.homOfLE_ι Y hEW)
      exact hq.symm ▸ hEV v.property
    have hu : k v ∈ off ⁻¹ᵁ U := (W.ι.apply_mem_image_iff).mp he
    exact hu
  let _ : IsAffine E.toScheme := hE
  have hAff : IsAffineOpen F := by
    have hR' : j.opensRange = F := TopologicalSpace.Opens.ext
      ((Scheme.Hom.coe_opensRange j).trans hR)
    exact hR' ▸ isAffineOpen_opensRange j
  let _ : Mono C.f := hC.mono_f
  let _ : Epi C.g := hC.epi_g
  refine ⟨E,hE,hyE,?_⟩
  intro s
  let B := p ⁻¹ᵁ Y.basicOpen s
  have hB : B ≤ F := p.preimage_mono (Y.basicOpen_le s)
  have hBa : IsAffineOpen B := by
    rw [show B = X.basicOpen (p.app E s) from Scheme.preimage_basicOpen p s]
    exact hAff.basicOpen _
  let eB := native_restricted_frame_iso C.X₁ U e B (hB.trans hFU)
  exact ⟨hBa,⟨eB⟩,native_framed_affine_quotient_lifts_on_integral C hC.exact B hBa eB⟩

end
end BiranII.NativeSelectedOffCenterPrincipalFramedWitness
