import BiranIINativeFlatPulledWeightedHigherVanishing
import BiranIINativeOldWeightedHOneTransfer
import BiranIINativePushforwardEpiBasis
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! The actual weighted flat-pulled Rees H¹ comparison over an arbitrary
commutative coefficient ring, preserving the same marked/away Cartesian
atlas, cofinal line and actual direct image. Includes the complete DVR,
not only the formal fraction fibre. No total finiteness is asserted. -/
namespace BiranII.NativeFlatPulledWeightedHOneOverRing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeFlatPulledAffineChart BiranII.NativeFlatPulledReesCharts
open BiranII.NativeFlatPulledWeightedIdeal BiranII.NativeFlatPulledGraphRegularPair
open BiranII.NativeFlatPulledWeightedDirectImage BiranII.NativeFlatPulledReesIntegral
open BiranII.NativeSelectedVerticalPrincipalAcyclicBasis BiranII.NativeLocalAcyclicPushforwardVanishing
open BiranII.NativeOpenExceptionalTwist BiranII.NativeWeightedLineDirectImage
open BiranII.NativeGenericPointLineResolution BiranII.NativeOldWeightedHOneTransfer
open BiranII.NativePushforwardEpiBasis
open BiranII.NativeGenericPointLineFlasque BiranII.NativeHOneGlobalCokernel
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u w
private theorem native_ring_generic_resolution_HOne_pushforward
    (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) (N : Y.Modules) (hM : HasNativeCofinalFrames M)
    (hP : ((nativeGenericLineResolutionRow M).map (pushforward p)).ShortExact)
    (eImg : (pushforward p).obj M ≅ N) :
    Nonempty (Cohomology M 1 ≃ₗ[k] Cohomology N 1) := by
  let S := nativeGenericLineResolutionRow M
  have hS : S.ShortExact := actual_native_generic_line_resolution_shortExact M hM
  let P := S.map (pushforward p)
  have hB₂ : Subsingleton (Cohomology S.X₂ 1) :=
    actual_native_flasque_HOne_subsingleton S.X₂
      (actual_native_generic_line_middle_isFlasque M)
  have hE₂ : Subsingleton (Cohomology P.X₂ 1) :=
    actual_native_flasque_HOne_subsingleton P.X₂
      (actual_native_generic_line_pushed_middle_isFlasque p M)
  let eB := actualNativeHOneGlobalCokernelOfAcyclicMiddle k S hS hB₂
  let eE := actualNativeHOneGlobalCokernelOfAcyclicMiddle k P hP hE₂
  let eP := actualNativePushforwardGlobalSectionsCokernel k p S.g
  exact ⟨eB.symm.trans (eP.symm.trans (eE.trans
    (cohomologyBaseLinearEquivOfIso k eImg 1)))⟩


/-- Genuine ground-linear H¹ comparison from a cofinal basis of actual
acyclic preimages and the actual weighted direct image. Local H¹=0
makes the canonical generic-line resolution remain short exact after
the same ordinary pushforward; no higher-direct-image assumption. -/
theorem actual_native_ring_generic_resolution_HOne_pushforward_of_acyclic_basis
    (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) (N : Y.Modules) (hM : HasNativeCofinalFrames M)
    {ι : Type w} (V : ι → Y.Opens) (hV : Opens.IsBasis (Set.range V))
    (hAcyc : ∀ i, Subsingleton (cohomologyOn M 1 (p ⁻¹ᵁ V i)))
    (eImg : (Scheme.Modules.pushforward p).obj M ≅ N) :
    Nonempty (Cohomology M 1 ≃ₗ[k] Cohomology N 1) := by
  let S := nativeGenericLineResolutionRow M
  have hS : S.ShortExact := actual_native_generic_line_resolution_shortExact M hM
  let F := S.map (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X)
  have hF : F.ShortExact := TauCeti.AlgebraicGeometry.Scheme.Modules.shortExact_map_toSheaf hS
  have hLift (i : ι) : Function.Surjective (S.g.app (p ⁻¹ᵁ V i)) := by
    have hLocal : Subsingleton (F.X₁.H' 1 (p ⁻¹ᵁ V i)) := hAcyc i
    exact CategoryTheory.Sheaf.H'.g_hom_app_surjective hF (p ⁻¹ᵁ V i) hLocal
  let P := Scheme.Modules.pushforward p
  let _ : Mono S.f := hS.mono_f
  have hEpi : Epi (P.map S.g) :=
    actual_native_pushforward_epi_of_basis_section_lifts p S.g V hV hLift
  have hExact : (S.map P).Exact :=
    hS.exact.map_of_mono_of_preservesKernel P inferInstance inferInstance
  have hMono : Mono (P.map S.f) := inferInstance
  have hP : (S.map P).ShortExact := ShortComplex.ShortExact.mk' hExact hMono hEpi
  exact native_ring_generic_resolution_HOne_pushforward k p M N hM hP eImg

/-- Same actual marked flat-pulled Rees atlas as the verified higher-zero
comparison. Retain the literal ground arrows and return a genuine
ground-linear H¹ equivalence for the actual weighted line and ePush. -/
theorem actual_native_ring_flat_pulled_weighted_HOne_comparison
    (k : Type u) [CommRing k] {T Y G : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] {ν : Type w}
    (f : T ⟶ Y) [Flat f] [IsAffineHom f] (b : G ⟶ Y)
    (D K₀ : Y.IdealSheafData) (U : ν → Y.affineOpens)
    (W : Y.Opens) (hW : W = D.support.compl) (hCover : W ⊔ (⨆ i, (U i).val) = ⊤)
    (l : ∀ i, Proj (grade (D.ideal (U i))) ⟶ G) (off : W.toScheme ⟶ G)
    (H : ∀ i, IsPullback (Proj.toSpecCoeff (grade (D.ideal (U i)))) (l i) (U i).property.fromSpec b)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
    (C : Type u) [CommRing C] (axis : ν → Fin 2 → C)
    (hGraphs : ∀ i, ∃ φ : MvPolynomial (Fin 2) C →+* Γ(Y,(U i).val),
      D.ideal (U i) = (RingHom.ker (MvPolynomial.eval (axis i))).map φ ∧ φ.Flat)
    (n : ν → ℕ)
    (hK : ∀ i, K₀.comap (U i).property.fromSpec =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (D.ideal (U i))))).ker ^ n i)
    (hKW : K₀.comap W.ι = ⊤)
    (hNe : ((D.comap f).support.compl : Set ↥T).Nonempty)
    (Q₀ : T.Modules) (hQ₀ : HasNativeCofinalFrames Q₀)
    (rT : T ⟶ Spec (CommRingCat.of k)) :
    let F := pullback b f
    let p := pullback.snd b f
    let K := K₀.comap f
    let H' := K.comap p
    let _ : T.Over (Spec (CommRingCat.of k)) := ⟨rT⟩
    let _ : F.Over (Spec (CommRingCat.of k)) := ⟨p ≫ rT⟩
    ∀ (M : F.Modules) (_hM : HasNativeCofinalFrames M)
      (_eM : M ≅ siteTensor ((Scheme.Modules.pullback p).obj Q₀) H'.sheaf),
      Nonempty (Cohomology M 1 ≃ₗ[k] Cohomology (siteTensor Q₀ K.sheaf) 1) := by
  classical
  intro F p K H' overT overF M hM eM
  let _ : T.Over (Spec (CommRingCat.of k)) := overT
  let _ : F.Over (Spec (CommRingCat.of k)) := overF
  let _ : p.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  obtain ⟨hP,_hStr,_hMap,⟨eImgH,_hι⟩⟩ :=
    actual_native_flat_pulled_weighted_direct_image f b D K₀ U W hCover l off H Hoff C axis hGraphs n hK hKW
  let _ : IsProper p := hP
  let _ : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian p
  let _ : IsIntegral F :=
    actual_native_flat_pulled_rees_integral f b D U W hW hCover l off H Hoff hNe
  let Q (i : ν) := nativeFlatPulledAffineChart f (U i)
  let B (i : ν) : CommRingCat.{u} := Γ(T,(Q i).V.val)
  let J (i : ν) : Ideal (B i) := (D.ideal (U i)).map (Q i).coeff.hom
  let j (i : ν) : Spec (B i) ⟶ T := (Q i).V.property.fromSpec
  let W' := f ⁻¹ᵁ W
  choose φ hJ hφ using hGraphs
  let x (i : ν) (a : Fin 2) : B i :=
    (Q i).coeff.hom (φ i (MvPolynomial.X a - MvPolynomial.C (axis i a)))
  have hReg (i : ν) : Ideal.span (Set.range (x i)) = J i ∧
      Ideal.span ({x i 0,x i 1} : Set (B i)) = J i ∧
      x i 0 ∈ (B i)⁰ ∧ x i 1 ∈ (B i)⁰ ∧
      Ideal.Quotient.mk (Ideal.span ({x i 0} : Set (B i))) (x i 1) ∈
        ((B i) ⧸ Ideal.span ({x i 0} : Set (B i)))⁰ :=
    actual_flat_pulled_graph_regular_pair (φ i) (hφ i) (Q i).coeff.hom (Q i).coeffFlat
      (axis i) (D.ideal (U i)) (hJ i)
  have hx (i : ν) (a : Fin 2) : x i a ∈ J i :=
    (hReg i).1 ▸ Ideal.subset_span ⟨a,rfl⟩
  have hOpenJ (i : ν) : IsOpenImmersion (j i) :=
    IsAffineOpen.isOpenImmersion_fromSpec (show IsAffineOpen (Q i).V.val from (Q i).V.property)
  have hChart (i : ν) : ∃ m : Proj (grade (J i)) ⟶ F,
      IsPullback (Proj.toSpecCoeff (grade (J i))) m (j i) p := by
    obtain ⟨m,_hm₁,_hm₂,Hm⟩ := actual_native_flat_pulled_rees_marked_chart f b D (U i) (Q i) (l i) (H i)
    exact ⟨m,Hm⟩
  choose m Hm using hChart
  have hmOpen (i : ν) : IsOpenImmersion (m i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (Hm i) (hOpenJ i)
  have hRange (i : ν) : (j i).opensRange = f ⁻¹ᵁ (U i).val :=
    (TopologicalSpace.Opens.ext ((Scheme.Hom.coe_opensRange (j i)).trans (Q i).V.property.range_fromSpec)).trans
      (Q i).preimage_eq
  have hCov : W' ⊔ (⨆ i, (j i).opensRange) = ⊤ := by
    change f ⁻¹ᵁ W ⊔ (⨆ i, (j i).opensRange) = ⊤
    rw [show (fun i => (j i).opensRange) = (fun i => f ⁻¹ᵁ (U i).val) from funext hRange,
      ← Scheme.Hom.preimage_iSup,← Scheme.Hom.preimage_sup,hCover,Scheme.Hom.preimage_top]
  obtain ⟨off',_ho₁,_ho₂,Ho⟩ := actual_native_pulled_rees_off_chart f b W off Hoff
  have hK' (i : ν) : K.comap (j i) =
      ofIdealTop (((J i) ^ n i).map (Scheme.ΓSpecIso (B i)).inv.hom) :=
    actual_native_flat_pulled_weighted_base_on_chart f D K₀ (U i) (Q i) (n i) (hK i)
  have hH (i : ν) : H'.comap (m i) = firstNativeExceptionalIdealSheaf (J i) ^ n i :=
    actual_native_weighted_base_chart_exceptional_power p K (J i) (j i) (n i) (m i) (Hm i) (hK' i)
  let _ : ∀ i, IsOpenImmersion (j i) := hOpenJ
  let _ : ∀ i, IsOpenImmersion (m i) := hmOpen
  have hI (i : ν) : (D.comap f).comap (j i) = Scheme.IdealSheafData.ofIdealTop
      ((J i).map (Scheme.ΓSpecIso (B i)).inv.hom) :=
    actual_native_flat_pulled_affine_ideal f D (U i) (Q i)
  let OT := SheafOfModules.unit T.ringCatSheaf
  let V := (Scheme.Modules.pullback p).obj Q₀
  let eL : M ≅ siteTensor ((Scheme.Modules.pullback p).obj OT)
      (siteTensor H'.sheaf V) :=
    eM ≪≫ TauCeti.SheafOfModules.tensorProductComm F.sheaf V H'.sheaf ≪≫
      (TauCeti.SheafOfModules.tensorProductUnitIsoLeft F.sheaf (siteTensor H'.sheaf V)).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft F.sheaf
        (N := siteTensor H'.sheaf V) (EPI.ActualPullbackOpenFrame.pullbackUnitIso p).symm
  let eMM : M ≅ (Scheme.Modules.pullback (𝟙 F)).obj M :=
    ((Scheme.Modules.pullbackId F).app M).symm
  let eTw (i : ν) : (Scheme.Modules.pullback (m i)).obj
      ((Scheme.Modules.pullback (𝟙 F)).obj H'.sheaf) ≅
      Proj.twistingSheaf (grade (J i)) (n i : ℤ) :=
    (Scheme.Modules.pullback (m i)).mapIso ((Scheme.Modules.pullbackId F).app H'.sheaf) ≪≫
      Classical.choice (actual_native_open_exceptional_power_twist
        (J i) (x i) (hx i) (hReg i).1 (m i) H' (n i) (hH i))
  let Frame := {U' : T.Opens // Nonempty
    (SheafOfModules.unit U'.toScheme.ringCatSheaf ≅ Q₀.restrict U'.ι)}
  let Qopen : Frame → T.Opens := fun a => a.val
  have hQopen : (⨆ i, Qopen i) = ⊤ := by
    apply top_unique
    intro y _hy
    obtain ⟨U',_hU,hy,he⟩ := hQ₀ ⊤ y (Opens.mem_top y)
    exact Opens.mem_iSup.mpr ⟨⟨U',he⟩,hy⟩
  let eQopen (a : Frame) :
      SheafOfModules.unit (Qopen a).toScheme.ringCatSheaf ≅ Q₀.restrict (Qopen a).ι :=
    Classical.choice a.property
  obtain ⟨E,_hE,_hPt,_hECov,hBasis,hAcyc⟩ :=
    actual_selected_vertical_native_principal_acyclic_basis p (𝟙 F) p p (𝟙 T)
      (Category.id_comp p) OT H'.sheaf M Q₀ (Iso.refl OT) eL M eMM hM
      (D.comap f) hNe W' off' Ho B J x hx (fun i => (hReg i).1) (fun i => (hReg i).2.1)
      j m Hm hCov hI n eTw Qopen hQopen eQopen
  let Vbase : (Σ y : T, Γ(T,E y)) → T.Opens := fun a => T.basicOpen a.2
  obtain ⟨ePush⟩ := actual_native_weighted_line_direct_image p Q₀ H' K M hQ₀ eM eImgH
  exact actual_native_ring_generic_resolution_HOne_pushforward_of_acyclic_basis k p M
    (siteTensor Q₀ K.sheaf) hM Vbase hBasis (fun i => hAcyc i 0) ePush

end
end BiranII.NativeFlatPulledWeightedHOneOverRing
