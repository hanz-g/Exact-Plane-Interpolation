import EPIPaperISexticOriginalCobleDVRSecondGlobalCentralNativeCutScheme
import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientPunctureChart

/-! Over each genuine ambient degree-one chart, the original central
puncture is literally the native coefficient cut localized at the
image of the degree-one coefficient. Both maps to the original
schemes are fixed by their Cartesian properties. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open scoped AlgebraicGeometry
universe u
section OpenLift
variable {X Y L : Scheme.{u}} (f : X ⟶ Y) (O : Y.Opens) (l : L ⟶ X)
variable [IsOpenImmersion l]

private theorem open_lift_range (h : f ⁻¹ᵁ O = l.opensRange) : Set.range (l ≫ f) ⊆ Set.range O.ι := by
  rintro y ⟨u,rfl⟩
  have hu : l u ∈ l.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨u,rfl⟩
  have hv : l u ∈ f ⁻¹ᵁ O := h.symm ▸ hu
  refine ⟨⟨f (l u),hv⟩,?_⟩
  exact (Scheme.Hom.comp_apply l f u).symm

private def openLift (h : f ⁻¹ᵁ O = l.opensRange) : L ⟶ O.toScheme :=
  IsOpenImmersion.lift O.ι (l ≫ f) (open_lift_range f O l h)

private theorem openLift_cartesian (h : f ⁻¹ᵁ O = l.opensRange) : IsPullback l (openLift f O l h) f O.ι := by
  have hc : l ≫ f = openLift f O l h ≫ O.ι :=
    (IsOpenImmersion.lift_fac O.ι (l ≫ f) (open_lift_range f O l h)).symm
  have he : f ⁻¹ᵁ O.ι.opensRange = l.opensRange :=
    (congrArg (fun V : Y.Opens => f ⁻¹ᵁ V) (Scheme.Opens.opensRange_ι O)).trans h
  exact (IsOpenImmersion.isPullback (openLift f O l h) l O.ι f hc he).flip
end OpenLift

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :=
  actualReesChart (J K v U) t
private abbrev C (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :=
  OriginalCobleDVRSecondGlobalDegreeOneCentralRing K v U t
private abbrev m := originalCobleDVRSecondGlobalDegreeOneCentralChart
private abbrev P := originalCobleDVRSecondCentralWithoutW K v

abbrev originalCobleDVRSecondGlobalOldPunctureParameter (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) : C K v U t :=
  Ideal.Quotient.mk (originalCobleDVRSecondGlobalDegreeOneTauIdeal K v U t)
    (algebraMap Γ(F K v,U.val) (B K v U t) t.val)

abbrev originalCobleDVRSecondGlobalOldPunctureLocalizationInclusion
    (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (C K v U t) (Localization.Away (originalCobleDVRSecondGlobalOldPunctureParameter K v U t))))

theorem originalCobleDVRSecondGlobalOldPuncture_preimage_native (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) :
    (m K v U t) ⁻¹ᵁ P K v = PrimeSpectrum.basicOpen (originalCobleDVRSecondGlobalOldPunctureParameter K v U t) := by
  let O := originalCobleDVRSecondAmbientWithoutW K v
  let c := originalCobleDVRSecondCentralToGlobal K v
  let a := originalCobleDVRSecondGlobalDegreeOneArrow K v U t
  let q := originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion K v U t
  let b : B K v U t := algebraMap Γ(F K v,U.val) (B K v U t) t.val
  let φ : CommRingCat.of (B K v U t) ⟶ CommRingCat.of (C K v U t) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (originalCobleDVRSecondGlobalDegreeOneTauIdeal K v U t))
  have hQ : q ≫ a = m K v U t ≫ c := (originalCobleDVRSecondGlobalDegreeOneCentralChart_cartesian K v U t).w
  have h : a ⁻¹ᵁ O = PrimeSpectrum.basicOpen b :=
    originalCobleDVRSecondAmbientWithoutW_preimage_degreeOne K v U t
  exact (Scheme.Hom.comp_preimage (m K v U t) c O).symm.trans
    ((congrArg (fun r => r ⁻¹ᵁ O) hQ.symm).trans
      ((Scheme.Hom.comp_preimage q a O).trans
        ((congrArg (fun V => q ⁻¹ᵁ V) h).trans (SpecMap_preimage_basicOpen φ b))))

private theorem punctureLocalization_open (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) :
    IsOpenImmersion (originalCobleDVRSecondGlobalOldPunctureLocalizationInclusion K v U t) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (C K v U t))
    (originalCobleDVRSecondGlobalOldPunctureParameter K v U t)

private theorem puncture_preimage_opensRange (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) :
    (m K v U t) ⁻¹ᵁ P K v =
      @Scheme.Hom.opensRange _ _ (originalCobleDVRSecondGlobalOldPunctureLocalizationInclusion K v U t)
        (punctureLocalization_open K v U t) := by
  let z := originalCobleDVRSecondGlobalOldPunctureParameter K v U t
  exact (originalCobleDVRSecondGlobalOldPuncture_preimage_native K v U t).trans
    (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (C K v U t)) z).symm

abbrev originalCobleDVRSecondGlobalOldPunctureNativeToGlobalPuncture
    (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :=
  @openLift _ _ _ (m K v U t) (P K v)
    (originalCobleDVRSecondGlobalOldPunctureLocalizationInclusion K v U t)
    (punctureLocalization_open K v U t) (puncture_preimage_opensRange K v U t)

theorem originalCobleDVRSecondGlobalOldPunctureNative_cartesian
    (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :
    IsPullback
      (originalCobleDVRSecondGlobalOldPunctureLocalizationInclusion K v U t ≫
        originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion K v U t)
      (originalCobleDVRSecondGlobalOldPunctureNativeToGlobalPuncture K v U t)
      (originalCobleDVRSecondGlobalDegreeOneArrow K v U t)
      (originalCobleDVRSecondCentralPunctureToGlobal K v) := by
  have h := @openLift_cartesian _ _ _ (m K v U t) (P K v)
    (originalCobleDVRSecondGlobalOldPunctureLocalizationInclusion K v U t)
    (punctureLocalization_open K v U t) (puncture_preimage_opensRange K v U t)
  exact h.paste_horiz (originalCobleDVRSecondGlobalDegreeOneCentralChart_cartesian K v U t)

end EPIPaperISexticProj.E0AlgebraicSpecialization
