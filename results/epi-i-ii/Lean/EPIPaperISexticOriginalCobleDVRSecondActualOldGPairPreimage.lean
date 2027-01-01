import EPIPaperISexticOriginalCobleDVRSecondOriginalCentralUnionAndSeam

/-! Every original central g-pair gives a literal Cartesian chart of
the same full original old inclusion, now transported through the
strict actual canonical old isomorphism. Its open range is the exact
preimage of the physical g chart, not a replacement of the old arm. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII TopologicalSpace
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev A (r : OriginalCobleDVRSecondCentralPairIndex K v) := Γ(F K v,r.U.val)
private abbrev I (r : OriginalCobleDVRSecondCentralPairIndex K v) := (originalCobleDVRSecondCenter K v).ideal r.U
private abbrev B (r : OriginalCobleDVRSecondCentralPairIndex K v) := actualReesChart (I K v r) r.tg
private abbrev V (r : OriginalCobleDVRSecondCentralPairIndex K v) := originalCobleDVRSecondAffineOldOpen K v r.U
private abbrev a (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  originalCobleDVRSecondGlobalDegreeOneArrow K v r.U r.tg
private abbrev j := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev f := originalCobleDVRSecondOldClosureToOriginal K v
private abbrev k := originalCobleDVRSecondOldClosureToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v

private theorem original_coble_old_to_second_factor_through_iso :
    f K v ≫ j K v = k K v ≫ c K v := by
  let _ : IsIso (f K v) := originalCobleDVRSecondOldClosureToOriginal_isIso K v
  change f K v ≫ ((inv (f K v) ≫ k K v) ≫ c K v) = _
  simp only [Category.assoc,IsIso.hom_inv_id_assoc]

theorem original_coble_actual_old_g_pair_cartesian
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    ∃ φ : B K v r →+* Γ(S K,(V K v r).val),
      Function.Surjective φ ∧
      φ.ker = Ideal.span (Set.singleton (reesChartRatio (I K v r) r.tg r.tτ)) ∧
      (∀ y : A K v r, φ (algebraMap (A K v r) (B K v r) y) =
        originalCobleDVRSecondAffineReduction K v r.U y) ∧
      IsPullback ((V K v r).property.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ))
        (V K v r).val.ι (a K v r) (j K v) := by
  have hI : I K v r = seamPairIdeal r.tg.val r.tτ.val :=
    (show I K v r = seamPairIdeal r.tτ.val r.tg.val from r.pair).trans
      (seamPairIdeal_symm r.tτ.val r.tg.val)
  obtain ⟨φ,hs,hk,hc⟩ := originalCobleDVRSecondOldBranchRing_of_actualPair K v
    r.U r.tg r.tτ r.domain r.tau_eq hI r.tau_regular
  obtain ⟨e,he,hP⟩ := originalCobleDVRSecondOldClosure_g_chart_over_old K v
    r.U r.tg r.tτ r.tau_eq r.g_regular φ hs hk hc
  let _ : IsIso (f K v) := originalCobleDVRSecondOldClosureToOriginal_isIso K v
  have hQ : IsPullback (k K v ≫ c K v) (f K v) (𝟙 (Y K v)) (j K v) :=
    IsPullback.of_vert_isIso
      ⟨(Category.comp_id _).trans (original_coble_old_to_second_factor_through_iso K v).symm⟩
  have h := hP.paste_vert hQ
  exact ⟨φ,hs,hk,hc,by simpa only [Category.comp_id,he] using h⟩

theorem original_coble_actual_old_preimage_of_g_pair_is_original_old_open
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    let _ : IsOpenImmersion (a K v r) :=
      originalCobleDVRSecondAmbientPairChart_isOpenImmersion K v (Sum.inr (r,true))
    (j K v) ⁻¹ᵁ (a K v r).opensRange = (V K v r).val := by
  let _ : IsOpenImmersion (a K v r) :=
    originalCobleDVRSecondAmbientPairChart_isOpenImmersion K v (Sum.inr (r,true))
  obtain ⟨φ,_,_,_,hP⟩ := original_coble_actual_old_g_pair_cartesian K v r
  let H := hP.flip
  let d := H.isoPullback
  apply Opens.ext
  change ((j K v) ⁻¹ᵁ (a K v r).opensRange : Set (S K)) = ((V K v r).val : Set (S K))
  have h₁ : Set.range (V K v r).val.ι = Set.range (d.hom ≫ pullback.fst (j K v) (a K v r)) :=
    congrArg (fun g : (V K v r).val.toScheme ⟶ S K => Set.range g) H.isoPullback_hom_fst.symm
  have h₂ : Set.range (d.hom ≫ pullback.fst (j K v) (a K v r)) =
      Set.range (pullback.fst (j K v) (a K v r)) :=
    congrArg (fun W : (S K).Opens => (W : Set (S K)))
      (Scheme.Hom.opensRange_comp_of_isIso d.hom (pullback.fst (j K v) (a K v r)))
  have h₃ : Set.range (pullback.fst (j K v) (a K v r)) =
      (((j K v) ⁻¹ᵁ (a K v r).opensRange) : Set (S K)) :=
    congrArg (fun W : (S K).Opens => (W : Set (S K)))
      (Scheme.Hom.opensRange_pullbackFst (a K v r) (j K v))
  have h₄ : Set.range (V K v r).val.ι = ((V K v r).val : Set (S K)) :=
    congrArg (fun W : (S K).Opens => (W : Set (S K))) (Scheme.Opens.opensRange_ι (V K v r).val)
  exact h₃.symm.trans (h₂.symm.trans (h₁.symm.trans h₄))

theorem original_coble_actual_old_g_pairs_cover_original_old :
    (⨆ r : OriginalCobleDVRSecondCentralPairIndex K v, (V K v r).val) = ⊤ :=
  originalCobleDVRSecondOldPairOpens_iSup K v

end EPIPaperISexticProj.E0AlgebraicSpecialization
