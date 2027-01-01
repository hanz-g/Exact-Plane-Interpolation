import EPIPaperISexticOriginalCobleDVRSecondGlobalOldClosureNativeComponents
import EPIPaperISexticOriginalCobleDVRSecondOriginalOldLocalCentralArrow

/-! On the actual g chart, the canonical old closure is the original
old affine open over the same original old fibre. The kernel equality
is the local schematic-closure result, not a choice of local lift. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) := actualReesChart (J K v U) t
private abbrev V (U : (F K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v U
private abbrev Aold (U : (F K v).affineOpens) := Γ(OriginalCobleGluedOldArm K,(V K v U).val)
private abbrev x := originalCobleDVRSecondOldClosureToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v

private theorem centralClosed : IsClosedImmersion (c K v) :=
  MorphismProperty.of_isPullback (originalCobleDVRSecondCentralOverOld_cartesian K v).flip
    (originalCobleDVROldToFirst_isClosedImmersion K v)

private theorem closureClosed : IsClosedImmersion (x K v ≫ c K v) := by
  let _ : IsClosedImmersion (c K v) := centralClosed K v
  let _ : IsClosedImmersion (x K v) := originalCobleDVRSecondOldClosureToCentral_isClosedImmersion K v
  infer_instance

/-- A comparison with the actual pullback chart, obtained from
equality of its ideal with the genuine old-ring map's kernel. -/
private theorem original_old_g_chart_diagram (U : (F K v).affineOpens)
    (tg : actualReesIndex (J K v U)) (φ : B K v U tg →+* Aold K v U)
    (hs : Function.Surjective φ)
    (hK : (x K v ≫ c K v).ker.comap (a K v U tg) = (Spec.map (CommRingCat.ofHom φ)).ker) :
    ∃ e : Spec (Aold K v U) ⟶ OriginalCobleDVRSecondOldClosure K v,
      IsPullback (Spec.map (CommRingCat.ofHom φ)) e (a K v U tg) (x K v ≫ c K v) := by
  let f := a K v U tg
  let l := x K v ≫ c K v
  let q := Spec.map (CommRingCat.ofHom φ)
  let p := pullback.fst f l
  let _ : IsClosedImmersion l := closureClosed K v
  let _ : IsClosedImmersion q := originalCobleDVRSecondOldNativeSpec_isClosedImmersion K v U tg φ hs
  let _ : IsClosedImmersion p := MorphismProperty.of_isPullback (IsPullback.of_hasPullback f l).flip
    (closureClosed K v)
  have h : p.ker = q.ker := (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion l f).trans hK
  let k := IsClosedImmersion.lift p q h.le
  let _ : IsIso k := IsClosedImmersion.isIso_lift p q h
  have h₀ : IsPullback q k (𝟙 _) p := IsPullback.of_vert_isIso
    ⟨(Category.comp_id q).trans (IsClosedImmersion.lift_fac p q h.le).symm⟩
  refine ⟨k ≫ pullback.snd f l,?_⟩
  change IsPullback q (k ≫ pullback.snd f l) f l
  simpa only [Category.id_comp] using h₀.paste_vert (IsPullback.of_hasPullback f l)

theorem originalCobleDVRSecondOldClosure_g_chart_over_old
    (U : (F K v).affineOpens) (tg tτ : actualReesIndex (J K v U))
    (hτ : tτ.val = originalCobleDVRSecondAffineTau K v U)
    (hgτ : ∀ y : Γ(F K v,U.val), tg.val * y ∈ Ideal.span (Set.singleton tτ.val) →
      y ∈ Ideal.span (Set.singleton tτ.val))
    (φ : B K v U tg →+* Aold K v U)
    (hs : Function.Surjective φ)
    (hk : φ.ker = Ideal.span (Set.singleton (reesChartRatio (J K v U) tg tτ)))
    (hc : ∀ y : Γ(F K v,U.val), φ (algebraMap Γ(F K v,U.val) (B K v U tg) y) =
      originalCobleDVRSecondAffineReduction K v U y) :
    ∃ e : (V K v U).val.toScheme ⟶ OriginalCobleDVRSecondOldClosure K v,
      e ≫ originalCobleDVRSecondOldClosureToOriginal K v = (V K v U).val.ι ∧
      IsPullback ((V K v U).property.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ)) e
        (a K v U tg) (x K v ≫ c K v) := by
  obtain ⟨e,h⟩ := original_old_g_chart_diagram K v U tg φ hs
    (originalCobleDVRSecondOldClosure_on_g_chart K v U tg tτ hτ hgτ φ hs hk hc)
  let i := (V K v U).property.isoSpec.hom
  let q := Spec.map (CommRingCat.ofHom φ)
  let f := a K v U tg
  let l := x K v ≫ c K v
  have hId : IsPullback (i ≫ q) (i ≫ e) f l := by
    have hh : IsPullback q e f l := h
    have hTop : IsPullback i (i ≫ e) e (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(Category.comp_id (i ≫ e)).symm⟩
    simpa only [Category.id_comp] using hTop.paste_horiz hh
  let d := originalCobleDVRSecondOldLocalToCentral K v U tg φ hc
  let _ : IsClosedImmersion (c K v) := centralClosed K v
  have hD : (i ≫ e) ≫ x K v = d := by
    apply (cancel_mono (c K v)).mp
    have h₁ : ((i ≫ e) ≫ x K v) ≫ c K v = (i ≫ q) ≫ f :=
      (Category.assoc _ _ _).trans hId.w.symm
    have h₂ : d ≫ c K v = (i ≫ q) ≫ f :=
      (pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm
    exact h₁.trans h₂.symm
  refine ⟨i ≫ e,?_ ,hId⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ originalCobleDVRSecondCentralToOld K v) hD).trans
      (originalCobleDVRSecondOldLocalToCentral_over_old K v U tg φ hc))

end EPIPaperISexticProj.E0AlgebraicSpecialization
