import BiranIINativeOfficialOrdinaryMarkedWeightedSections
import BiranIINativeSelectedVerticalPrincipalAcyclicBasis
import BiranIINativeAffineAcyclicChartPullbackAllDegree
import BiranIINativeFlatPulledWeightedIdeal
import BiranIINativeOpenExceptionalTwist
import EPIActualNativeFrameTransport
import BiranIINativeCofinalSiteTensorFrame
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier

/-! All-degree version of the actual ordinary marked OFFICIAL blowup
comparison. The original finite marked roster and canonical β are
unchanged. The already verified ordinary weighted image supplies
the direct image; the actual regular two-generator Rees charts
supply the positive-degree local acyclic basis. No assumed cohomology
comparison and no replacement by a formal degeneration. -/
namespace BiranII.NativeOfficialOrdinaryMarkedWeightedAllDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceMarkedCoordinateRoster
open BiranII.NativeOrdinaryMarkedReesWeightedImage BiranII.SecondCenterDisjointIdealBaseChange
open BiranII.OriginalMarkedCoordinateRegularPair BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeFlatPulledWeightedIdeal BiranII.NativeOpenExceptionalTwist
open BiranII.NativeWeightedLineDirectImage BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open BiranII.NativeSelectedVerticalPrincipalAcyclicBasis BiranII.NativeAffineAcyclicChartPullbackAllDegree
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport
open BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry BigOperators nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

/-- The actual same weighted line on the ordinary blowup preserves
all cohomology of the base weighted line. The nonempty actual
off-center open is an explicit geometric input (for the original
plane and second blowup it can be witnessed by an ordinary moving
line outside the finite other marked roster). -/
theorem actual_native_official_ordinary_marked_weighted_all_degree
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hNe : (((⨅ i, (m i).ker : Y.IdealSheafData).support.compl) : Set ↥Y).Nonempty)
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∀ n : ι → ℕ,
      let K : Y.IdealSheafData := ∏ i, (m i).ker ^ n i
      let H := K.comap β
      let L := siteTensor ((Scheme.Modules.pullback β).obj Q) H.sheaf
      HasNativeCofinalFrames L ∧
        ∀ d : ℕ, Nonempty (Cohomology L d ≃ₗ[k] Cohomology (siteTensor Q K.sheaf) d) := by
  classical
  intro I β overY overX n K H L
  let X := I.blowup
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : β.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have hSuppProper : I.support ≠ ⊤ := by
    intro he
    obtain ⟨z,hz⟩ := hNe
    have hz' : z ∉ I.support := hz
    exact hz' (he.symm ▸ (show z ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ z))
  let _ : IsIntegral X := I.isIntegral_blowup hSuppProper
  obtain ⟨hProper,_hStr,_hMap,⟨eImgH,_hCompat⟩⟩ :=
    actual_native_official_ordinary_marked_weighted_image_all π m hbase distinct n
  let _ : IsProper β := hProper
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian β
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer⟩ :=
    actual_original_surface_marked_pruned_coordinate_roster π m hbase distinct
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ i, IsClosedImmersion (m i) := fun i =>
    isClosedImmersion_of_comp_eq_id π (m i) (hbase i)
  let _ : ∀ i, QuasiCompact (m i) := fun i => by
    constructor
    intro U _ _
    exact (Set.toFinite ((m i) ⁻¹' U : Set (PrimeSpectrum k))).isCompact
  let R (i : ι) : CommAlgCat.{u} k := CommAlgCat.of k (A i)
  let ρ (i : ι) : R i →ₐ[k] k := originalSurfaceAffinePointCoeff
    (v := v i) (p := m i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)
  let J (i : ι) : Ideal (R i) := RingHom.ker (ρ i).toRingHom
  let x (i : ι) (b : Fin 2) : A i := coord i (MvPolynomial.X b)
  have hReg (i : ι) := actual_original_marked_coordinate_regular_pair (coord i) (ρ i) (hKer i) (hEtale i)
  have hxJ (i : ι) : Ideal.span (Set.range (x i)) = J i := (hKer i).symm
  have hx (i : ι) (b : Fin 2) : x i b ∈ J i := hxJ i ▸ Ideal.subset_span ⟨b,rfl⟩
  have hρ (i : ι) : Spec.map (CommRingCat.ofHom (ρ i).toRingHom) ≫ v i = m i :=
    original_surface_affine_point_reads_label (v := v i) (p := m i) (π := π)
      (hp := owns i) (hv := hv i) (hpk := hbase i)
  have hSupport (i : ι) : ((m i).ker.support : Set ↥Y) = Set.range (m i) := by
    rw [Scheme.Hom.support_ker,(m i).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : Pairwise (fun i j => Disjoint ((m i).ker.support : Set ↥Y)
      ((m j).ker.support : Set ↥Y)) := by
    intro i j hij
    rw [hSupport i,hSupport j]
    exact (avoid i j hij.symm).mono_left (owns i)
  have hI : I = ∏ i, (m i).ker :=
    disjoint_supported_ideal_iInf_eq_product (fun i => (m i).ker) hd
  have hSupp : (I.support : Set ↥Y) = ⋃ i, Set.range (m i) := by
    rw [hI,coe_support_prod]
    simp only [hSupport]
  have hOwn (i : ι) : EPI.Incidence.Coble.BlowCenter.sheaf (J i) = I.comap (v i) := by
    have h := actual_native_ordinary_weighted_ideal_own_chart m R v ρ hρ avoid (fun _ => 1) i
    have h₀ : (∏ j, (m j).ker).comap (v i) =
        EPI.Incidence.Coble.BlowCenter.sheaf (J i) := by
      simpa only [pow_one,EPI.Incidence.Coble.BlowCenter.sheaf,J] using h
    exact ((congrArg (fun I' : Y.IdealSheafData => I'.comap (v i)) hI).trans h₀).symm
  let l (i : ι) : Proj (reesAlgebra.grade (J i)) ⟶ X :=
    EPI.Incidence.Coble.BlowCenter.place (J i) I (v i) (hOwn i)
  let _ : ∀ i, IsOpenImmersion (l i) := fun i =>
    EPI.Incidence.Coble.BlowCenter.place_open (J i) I (v i) (hOwn i)
  have HC (i : ι) : IsPullback (Proj.toSpecCoeff (reesAlgebra.grade (J i))) (l i) (v i) β :=
    EPI.Incidence.Coble.BlowCenter.square (J i) I (v i) (hOwn i)
  let W : Y.Opens := I.support.compl
  let _ : IsIso (β ∣_ W) := I.isIso_blowupToBase_restrict_compl_support
  let E : W.toScheme ≅ (β ⁻¹ᵁ W).toScheme := (asIso (β ∣_ W)).symm
  let off : W.toScheme ⟶ X := E.hom ≫ (β ⁻¹ᵁ W).ι
  have he : E.hom ≫ (β ∣_ W) = 𝟙 W.toScheme := (asIso (β ∣_ W)).inv_hom_id
  have HO : IsPullback (𝟙 W.toScheme) off W.ι β := by
    refine (isPullback_morphismRestrict β W).of_iso' E (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (he.trans (Category.id_comp _).symm) ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hCov : W ⊔ (⨆ i, (v i).opensRange) = ⊤ := by
    apply top_unique
    intro y _
    by_cases hy : y ∈ W
    · exact Opens.mem_sup.mpr (Or.inl hy)
    · have hs : y ∈ (I.support : Set ↥Y) := by
        change ¬ y ∉ (I.support : Set ↥Y) at hy
        exact not_not.mp hy
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hSupp ▸ hs)
      exact Opens.mem_sup.mpr (Or.inr (Opens.mem_iSup.mpr ⟨i,owns i hi⟩))
  have hK (i : ι) : K.comap (v i) = ofIdealTop
      (((J i)^n i).map (Scheme.ΓSpecIso (CommRingCat.of (A i))).inv.hom) :=
    actual_native_ordinary_weighted_ideal_own_chart m R v ρ hρ avoid n i
  have hH (i : ι) : H.comap (l i) = firstNativeExceptionalIdealSheaf (J i)^n i :=
    actual_native_weighted_base_chart_exceptional_power β K (J i) (v i) (n i) (l i) (HC i) (hK i)
  have hCart : H.IsEffectiveCartier := by
    have hProd : (∏ i, ((m i).ker).comap β).IsEffectiveCartier := by
      rw [← comap_prod,← hI]
      exact I.isEffectiveCartier_comap_blowupToBase
    have hEach (i : ι) : (((m i).ker).comap β).IsEffectiveCartier :=
      TauCeti.isEffectiveCartier_prod_iff.mp hProd i (Finset.mem_univ i)
    change ((∏ i, (m i).ker^n i).comap β).IsEffectiveCartier
    rw [comap_prod]
    simp only [comap_pow]
    exact TauCeti.isEffectiveCartier_prod (fun i _ => TauCeti.isEffectiveCartier_pow (hEach i) _)
  have hFrameH : HasNativeCofinalFrames H.sheaf := by
    apply ideal_hasNativeCofinalFrames H
    intro z
    obtain ⟨U,hU,b,hb,hId⟩ := hCart z
    exact ⟨U,hU,b,(Commute.isRegular_iff (fun r => mul_comm b r)).mpr hb,hId⟩
  have hM : HasNativeCofinalFrames L :=
    actual_site_tensor_has_native_cofinal_frames _ _ (pullback_hasNativeCofinalFrames β Q hQ) hFrameH
  let OT := SheafOfModules.unit Y.ringCatSheaf
  let V := (Scheme.Modules.pullback β).obj Q
  let eL : L ≅ siteTensor ((Scheme.Modules.pullback β).obj OT) (siteTensor H.sheaf V) :=
    TauCeti.SheafOfModules.tensorProductComm X.sheaf V H.sheaf ≪≫
      (TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf (siteTensor H.sheaf V)).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
        (N := siteTensor H.sheaf V) (EPI.ActualPullbackOpenFrame.pullbackUnitIso β).symm
  let eMM : L ≅ (Scheme.Modules.pullback (𝟙 X)).obj L :=
    ((Scheme.Modules.pullbackId X).app L).symm
  let eTw (i : ι) : (Scheme.Modules.pullback (l i)).obj
      ((Scheme.Modules.pullback (𝟙 X)).obj H.sheaf) ≅
      Proj.twistingSheaf (grade (J i)) (n i : ℤ) :=
    (Scheme.Modules.pullback (l i)).mapIso ((Scheme.Modules.pullbackId X).app H.sheaf) ≪≫
      Classical.choice (actual_native_open_exceptional_power_twist (J i) (x i)
        (hx i) (hxJ i) (l i) H (n i) (hH i))
  have hIChart (i : ι) : I.comap (v i) = ofIdealTop
      ((J i).map (Scheme.ΓSpecIso (CommRingCat.of (A i))).inv.hom) := (hOwn i).symm
  let Frame := {U' : Y.Opens // Nonempty (SheafOfModules.unit U'.toScheme.ringCatSheaf ≅ Q.restrict U'.ι)}
  let Qopen : Frame → Y.Opens := fun a => a.val
  have hQopen : (⨆ i, Qopen i) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨U',_hU,hy,he'⟩ := hQ ⊤ y (Opens.mem_top y)
    exact Opens.mem_iSup.mpr ⟨⟨U',he'⟩,hy⟩
  let eQopen (a : Frame) : SheafOfModules.unit (Qopen a).toScheme.ringCatSheaf ≅ Q.restrict (Qopen a).ι :=
    Classical.choice a.property
  obtain ⟨B,_hB,_hPt,_hBCov,hBasis,hAcyc⟩ :=
    actual_selected_vertical_native_principal_acyclic_basis β (𝟙 X) β β (𝟙 Y)
      (Category.id_comp β) OT H.sheaf L Q (Iso.refl OT) eL L eMM hM
      I hNe W off HO (fun i => CommRingCat.of (A i)) J x hx hxJ (fun i => (hReg i).2.2.1)
      v l HC hCov hIChart n eTw Qopen hQopen eQopen
  let Vbase : (Σ y : Y, Γ(Y,B y)) → Y.Opens := fun a => Y.basicOpen a.2
  obtain ⟨ePush⟩ := actual_native_weighted_line_direct_image β Q H K L hQ (Iso.refl _) eImgH
  exact ⟨hM,fun d => actual_native_ring_acyclic_basis_all_degree_comparison k β L
    (siteTensor Q K.sheaf) Vbase hBasis hAcyc ePush d⟩

end
end BiranII.NativeOfficialOrdinaryMarkedWeightedAllDegree
