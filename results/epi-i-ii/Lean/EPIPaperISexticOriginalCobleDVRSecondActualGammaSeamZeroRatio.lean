import EPIPaperISexticOriginalCobleDVRSecondOriginalCentralUnionAndSeam
import EPIPaperISexticOriginalCobleDVRSecondActualGammaZeroRatioFactor

/-! In the actual g-chart of every original regular pair, the
original geometric Γ seam is the zero of the genuine ratio τ/g.
This concerns the named arrows on the same global Old, W and Γ. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  (originalCobleDVRSecondCenter K v).ideal r.U
private abbrev D (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  Γ(F K v,r.U.val) ⧸ J K v r
private abbrev x := originalCobleDVRSecondOldClosureToCentral K v
private abbrev f := originalCobleDVRSecondOldClosureToOriginal K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev p₀ := originalCobleDVRSecondCentralToOld K v
private abbrev w := originalCobleDVRSecondGlobalWToSecond K v
private abbrev q := originalCobleDVRSecondGlobalWToGamma K v
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev o := originalCobleDVROldToFirst K v
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev s := originalCobleDVRSecondCentralGammaToW K v

theorem seam_spec_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (α : A →+* B) (β : B →+* C) :
    Spec.map (CommRingCat.ofHom β) ≫ Spec.map (CommRingCat.ofHom α) =
      Spec.map (CommRingCat.ofHom (β.comp α)) :=
  (Spec.map_comp (CommRingCat.ofHom α) (CommRingCat.ofHom β)).symm.trans
    (congrArg Spec.map (CommRingCat.ofHom_comp α β).symm)

private theorem equals_seam_of_actual_old_ambient_factor {T : Scheme.{u}}
    (z : T ⟶ OriginalCobleDVRSecondGlobalExceptionalOverGamma K v)
    (y : T ⟶ OriginalCobleDVRSecondOldClosure K v)
    (h : z ≫ w K v = (y ≫ x K v) ≫ c K v) :
    z = (z ≫ q K v) ≫ s K v := by
  let Wc := originalCobleDVRSecondGlobalWToCentral K v
  let Xc := originalCobleDVRSecondCentralOldInclusion K v
  let i := originalCobleDVRSecondCenterInclusion K v
  let _ : IsClosedImmersion (o K v) := originalCobleDVROldToFirst_isClosedImmersion K v
  let _ : IsIso (f K v) := originalCobleDVRSecondOldClosureToOriginal_isIso K v
  have hW : IsPullback (w K v) (q K v) (π K v) i := IsPullback.of_hasPullback _ _
  have hX₀ := (originalCobleDVRSecondCentralOverOld_cartesian K v).w
  have hy : y ≫ f K v = (z ≫ q K v) ≫ a K := by
    apply (cancel_mono (o K v)).mp
    calc
      (y ≫ f K v) ≫ o K v = ((y ≫ x K v) ≫ p₀ K v) ≫ o K v := by
        change (y ≫ x K v ≫ p₀ K v) ≫ o K v = _
        simp only [Category.assoc]
      _ = ((y ≫ x K v) ≫ c K v) ≫ π K v :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun k => (y ≫ x K v) ≫ k) hX₀.symm).trans (Category.assoc _ _ _).symm)
      _ = (z ≫ w K v) ≫ π K v := congrArg (fun k => k ≫ π K v) h.symm
      _ = (z ≫ q K v) ≫ i :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun k => z ≫ k) hW.w).trans (Category.assoc _ _ _).symm)
      _ = ((z ≫ q K v) ≫ a K) ≫ o K v := (Category.assoc _ _ _).symm
  have hx : (y ≫ f K v) ≫ Xc = y ≫ x K v := by
    change (y ≫ f K v) ≫ (inv (f K v) ≫ x K v) = _
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  have hSeam := (originalCobleDVRSecondCentralGammaSeam_cartesian K v).w
  have hMid : a K ≫ Xc = s K v ≫ Wc := hSeam
  have hWC : Wc ≫ c K v = w K v := originalCobleDVRSecondGlobalWToCentral_over_ambient K v
  have hq : s K v ≫ q K v = 𝟙 _ := originalCobleDVRSecondCanonicalOldSeam_over_originalGamma K v
  apply hW.hom_ext
  · calc
      z ≫ w K v = (y ≫ x K v) ≫ c K v := h
      _ = ((y ≫ f K v) ≫ Xc) ≫ c K v := congrArg (fun k => k ≫ c K v) hx.symm
      _ = (((z ≫ q K v) ≫ a K) ≫ Xc) ≫ c K v :=
        congrArg (fun k => (k ≫ Xc) ≫ c K v) hy
      _ = (z ≫ q K v) ≫ (a K ≫ Xc) ≫ c K v := by simp only [Category.assoc]
      _ = (z ≫ q K v) ≫ (s K v ≫ Wc) ≫ c K v :=
        congrArg (fun k => (z ≫ q K v) ≫ k ≫ c K v) hMid
      _ = ((z ≫ q K v) ≫ s K v) ≫ (Wc ≫ c K v) := by simp only [Category.assoc]
      _ = _ := congrArg (fun k => ((z ≫ q K v) ≫ s K v) ≫ k) hWC
  · exact ((Category.assoc _ _ _).trans
      ((congrArg (fun k : OriginalCobleActualStrictTransform K ⟶ OriginalCobleActualStrictTransform K =>
        (z ≫ q K v) ≫ k) hq).trans (Category.comp_id _))).symm

theorem originalCobleDVRSecondGammaSeam_is_zero_tau_over_g
    (r : OriginalCobleDVRSecondCentralPairIndex K v)
    (E : nativeExceptionalChartRing (J K v r) r.tg ≃+* (D K v r)[X])
    (he : ∀ z : D K v r, E (nativeExceptionalChartBase (J K v r) r.tg z) = Polynomial.C z)
    (heX : E (nativeExceptionalChartQuotient (J K v r) r.tg
      (reesChartRatio (J K v r) r.tg r.tτ)) = Polynomial.X) :
    originalCobleDVRSecondCenterAffineChart K v r.U ≫ s K v =
      Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff.comp E.toRingHom)) ≫
        nativeExceptionalFibreChart (J K v r) r.tg ≫
        originalCobleDVRSecondNativeExceptionalToGlobalW K v r.U := by
  let U := r.U
  let I := J K v r
  let g := r.tg
  let τ := r.tτ
  let Dc := D K v r
  let V := originalCobleDVRSecondAffineOldOpen K v U
  let eV := V.property.isoSpec
  let α : nativeExceptionalChartRing I g →+* Dc := Polynomial.constantCoeff.comp E.toRingHom
  let m := nativeExceptionalChartQuotient I g
  let b := nativeExceptionalChartBase I g
  let j := originalCobleDVRSecondCenterAffineChart K v U
  let n := originalCobleDVRSecondNativeExceptionalToGlobalW K v U
  let d := nativeExceptionalFibreChart I g
  let z₀ := Spec.map (CommRingCat.ofHom α)
  let z := (z₀ ≫ d) ≫ n
  let u := originalCobleDVRSecondGlobalDegreeOneArrow K v U g
  have hI : I = seamPairIdeal g.val τ.val :=
    r.pair.trans (seamPairIdeal_symm _ _)
  obtain ⟨φ,hφ,hk,hc⟩ := originalCobleDVRSecondOldBranchRing_of_actualPair K v U g τ
    r.domain r.tau_eq hI r.tau_regular
  obtain ⟨σ,hσ,hα⟩ := originalCobleDVRSecondGammaZeroRatio_factors_actual_old_chart K v r φ hφ hk E he heX
  obtain ⟨e,_,hPB⟩ := originalCobleDVRSecondOldClosure_g_chart_over_old K v U g τ
    r.tau_eq r.g_regular φ hφ hk hc
  let β := Spec.map (CommRingCat.ofHom σ) ≫ eV.inv
  let y := β ≫ e
  let η := eV.hom ≫ Spec.map (CommRingCat.ofHom φ)
  have hβ : β ≫ η = Spec.map (CommRingCat.ofHom (α.comp m)) := by
    calc
      β ≫ η = Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom φ) := by
        simp only [β,η,Category.assoc,Iso.inv_hom_id_assoc]
      _ = Spec.map (CommRingCat.ofHom (σ.comp φ)) := seam_spec_comp φ σ
      _ = _ := congrArg (fun k => Spec.map (CommRingCat.ofHom k)) hσ
  have hy : (y ≫ x K v) ≫ c K v = Spec.map (CommRingCat.ofHom (α.comp m)) ≫ u := by
    have hh : η ≫ u = e ≫ (x K v ≫ c K v) := hPB.w
    calc
      (y ≫ x K v) ≫ c K v = β ≫ (e ≫ (x K v ≫ c K v)) := by simp only [y,Category.assoc]
      _ = β ≫ (η ≫ u) := congrArg (fun k => β ≫ k) hh.symm
      _ = (β ≫ η) ≫ u := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun k => k ≫ u) hβ
  let t := originalCobleDVRSecondGlobalReesChart K v U
  let dP := nativeExceptionalFibreToProj I
  let u₀ := ambientNativeChartArrow I g
  have hn : n ≫ w K v = dP ≫ t :=
    (originalCobleDVRSecondNativeExceptionalToGlobalW_cartesian K v U).w.symm
  have hz : z ≫ w K v = Spec.map (CommRingCat.ofHom (α.comp m)) ≫ u := by
    calc
      z ≫ w K v = (z₀ ≫ d) ≫ (n ≫ w K v) := Category.assoc _ _ _
      _ = (z₀ ≫ d) ≫ (dP ≫ t) := congrArg (fun k => (z₀ ≫ d) ≫ k) hn
      _ = z₀ ≫ (d ≫ dP) ≫ t := by simp only [Category.assoc]
      _ = z₀ ≫ (Spec.map (CommRingCat.ofHom m) ≫ u₀) ≫ t :=
        congrArg (fun k => z₀ ≫ k ≫ t) (nativeExceptionalFibreChart_proj I g)
      _ = (z₀ ≫ Spec.map (CommRingCat.ofHom m)) ≫ (u₀ ≫ t) :=
        (congrArg (fun k => z₀ ≫ k) (Category.assoc (Spec.map (CommRingCat.ofHom m)) u₀ t)).trans
          (Category.assoc z₀ (Spec.map (CommRingCat.ofHom m)) (u₀ ≫ t)).symm
      _ = _ := congrArg (fun k => k ≫ u) (seam_spec_comp m α)
  let dC := nativeExceptionalFibreToCentre I
  have hnΓ : n ≫ q K v = dC ≫ j := originalCobleDVRSecondNativeExceptionalToGlobalW_over_Gamma K v U
  have hbase : z₀ ≫ Spec.map (CommRingCat.ofHom b) = 𝟙 (Spec (CommRingCat.of Dc)) :=
    (seam_spec_comp b α).trans ((congrArg (fun k => Spec.map (CommRingCat.ofHom k)) hα).trans
      ((congrArg Spec.map CommRingCat.ofHom_id).trans (Spec.map_id _)))
  have hzΓ : z ≫ q K v = j := by
    calc
      _ = (z₀ ≫ d) ≫ (n ≫ q K v) := Category.assoc _ _ _
      _ = (z₀ ≫ d) ≫ (dC ≫ j) := congrArg (fun k => (z₀ ≫ d) ≫ k) hnΓ
      _ = (z₀ ≫ (d ≫ dC)) ≫ j := by simp only [Category.assoc]
      _ = (z₀ ≫ Spec.map (CommRingCat.ofHom b)) ≫ j :=
        congrArg (fun k => (z₀ ≫ k) ≫ j) (nativeExceptionalFibreChart_centre I g)
      _ = _ := (congrArg (fun k => k ≫ j) hbase).trans (Category.id_comp _)
  calc
    j ≫ s K v = (z ≫ q K v) ≫ s K v := congrArg (fun k => k ≫ s K v) hzΓ.symm
    _ = z := (equals_seam_of_actual_old_ambient_factor K v z y (hz.trans hy.symm)).symm
    _ = _ := Category.assoc _ _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization
