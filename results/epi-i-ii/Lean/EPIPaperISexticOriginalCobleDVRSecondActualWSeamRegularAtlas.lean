import EPIPaperISexticOriginalCobleDVRSecondActualWSeamNativePairIdeal
import EPIActualAffineOpenSpecRingSpan

/-! The actual original Γ seam ideal is regular-principal on every
point of the genuine global W. On a physical g chart its generator
is the true reduction of τ/g, identified with polynomial X over the
actual centre quotient. On a τ chart the original old component is
empty. No chosen global product coordinates or line degrees enter. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII TopologicalSpace
open EPIPaperI.CobleSecondBlowupChart Scheme.IdealSheafData EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev w := originalCobleDVRSecondGlobalWToSecond K v
private abbrev w₀ := originalCobleDVRSecondGlobalWToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev s := originalCobleDVRSecondCentralGammaToW K v
private abbrev J := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev D := (s K v).ker
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev P := OriginalCobleDVRSecondCentralPairIndex K v
private abbrev B (r : P K v) (t : actualReesIndex (I K v r.U)) :=
  CommRingCat.of (actualReesChart (I K v r.U) t)
private abbrev C (r : P K v) (t : actualReesIndex (I K v r.U)) :=
  CommRingCat.of (nativeExceptionalChartRing (I K v r.U) t)
private abbrev a (r : P K v) (t : actualReesIndex (I K v r.U)) :=
  originalCobleDVRSecondGlobalDegreeOneArrow K v r.U t
private abbrev n (r : P K v) (t : actualReesIndex (I K v r.U)) :=
  originalCobleDVRSecondGlobalWNativeChart K v r.U t
private abbrev q (r : P K v) (t : actualReesIndex (I K v r.U)) : B K v r t ⟶ C K v r t :=
  CommRingCat.ofHom (nativeExceptionalChartQuotient (I K v r.U) t)
private abbrev z (r : P K v) : B K v r r.tg :=
  reesChartRatio (I K v r.U) r.tg r.tτ
private abbrev z₀ (r : P K v) : C K v r r.tg := (q K v r r.tg) (z K v r)
private abbrev specIdeal (R : CommRingCat.{u}) (L : Ideal R) : (Spec R).IdealSheafData :=
  ofIdealTop (L.map (Scheme.ΓSpecIso R).inv.hom)

private theorem actual_W_native_open (r : P K v) (t : actualReesIndex (I K v r.U)) :
    IsOpenImmersion (n K v r t) :=
  original_Coble_DVR_second_global_W_native_principal_isOpenImmersion K v r.U t
attribute [local instance] actual_W_native_open

private theorem seam_unit_region (x : W K v) (hx : x ∈ (D K v).support.compl) :
    ∃ U : (W K v).affineOpens, x∈U.val ∧
      ∃ g : Γ(W K v,U.val), IsRegular g ∧ (D K v).ideal U=Ideal.span (Set.singleton g) := by
  obtain ⟨V,hVa,hV,hVS⟩ := exists_isAffineOpen_mem_and_subset hx
  let U : (W K v).affineOpens := ⟨V,hVa⟩
  have hOne : (1 : Γ(W K v,V)) ∈ (D K v).sections V :=
    (one_mem_sections_iff_le_support_compl (D K v) V).mpr hVS
  have hs : (D K v).sections V = ⊤ := Ideal.eq_top_of_isUnit_mem _ hOne isUnit_one
  exact ⟨U,hV,1,isRegular_one,((D K v).sections_eq_ideal U).symm.trans
    (hs.trans Ideal.span_singleton_one.symm)⟩

private theorem seam_g_range (r : P K v) (x : W K v) (hx : x ∈ (n K v r r.tg).opensRange) :
    ∃ U : (W K v).affineOpens, x∈U.val ∧
      ∃ g : Γ(W K v,U.val), IsRegular g ∧ (D K v).ideal U=Ideal.span (Set.singleton g) := by
  let f := n K v r r.tg
  let U : (W K v).affineOpens := ⟨f.opensRange,isAffineOpen_opensRange f⟩
  let hTop : (⊤ : (Spec (C K v r r.tg)).Opens) ≤ f ⁻¹ᵁ U.val := f.preimage_opensRange.ge
  let e := actualAffineOpenSpecRead f U.val rfl hTop
  let g := e.symm (z₀ K v r)
  have hR := original_coble_actual_W_seam_native_g_ratio_regular K v r
  have hg : IsRegular g := by
    apply (Commute.isRegular_iff (fun b : Γ(W K v,U.val) => mul_comm g b)).mpr
    intro a b h
    apply e.injective
    apply hR.left
    have hE : e g=z₀ K v r := e.apply_symm_apply _
    simpa only [map_mul,hE] using congrArg e h
  have hI : (D K v).ideal U = Ideal.span (Set.singleton g) :=
    actual_affine_open_ideal_span_from_native_Spec f U rfl hTop (D K v) (z₀ K v r)
      (original_coble_actual_W_seam_ideal_on_g_pair K v r)
  exact ⟨U,hx,g,hg,hI⟩

theorem original_coble_actual_W_seam_ideal_regular_principal_everywhere (x : W K v) :
    ∃ U : (W K v).affineOpens, x∈U.val ∧
      ∃ g : Γ(W K v,U.val), IsRegular g ∧ (D K v).ideal U=Ideal.span (Set.singleton g) := by
  obtain ⟨U,hD,tτ,tg,hτ,hI,hg,ht,hcov⟩ :=
    originalCobleDVRSecond_central_point_has_native_pair_chart K v (w₀ K v x)
  let r : P K v := ⟨U,tτ,tg,hD,hτ,hI,hg,ht⟩
  have hw : c K v (w₀ K v x)=w K v x :=
    (Scheme.Hom.comp_apply (w₀ K v) (c K v) x).symm.trans
      (congrArg (fun f : W K v ⟶ Y K v => f x) (originalCobleDVRSecondGlobalWToCentral_over_ambient K v))
  rcases hcov with hτ' | hg'
  · obtain ⟨y,hy⟩ := hτ'
    obtain ⟨b,_,hb⟩ := Scheme.exists_preimage_of_isPullback
      (original_Coble_DVR_second_global_W_native_principal_cartesian K v r.U r.tτ) y x (hy.trans hw)
    have hP : (n K v r r.tτ) ⁻¹ᵁ (D K v).support.compl = ⊤ :=
      (comap_eq_top_iff (D K v) (n K v r r.tτ)).mp (original_coble_actual_W_seam_ideal_on_tau_pair K v r)
    have hbP : b∈(n K v r r.tτ) ⁻¹ᵁ (D K v).support.compl := hP.ge (Opens.mem_top b)
    exact seam_unit_region K v x
      ((congrArg (fun p : W K v => p∈(D K v).support.compl) hb).mp
        ((Scheme.Hom.mem_preimage (n K v r r.tτ)).mp hbP))
  · obtain ⟨y,hy⟩ := hg'
    obtain ⟨b,_,hb⟩ := Scheme.exists_preimage_of_isPullback
      (original_Coble_DVR_second_global_W_native_principal_cartesian K v r.U r.tg) y x (hy.trans hw)
    let _ : IsOpenImmersion (n K v r r.tg) := actual_W_native_open K v r r.tg
    exact seam_g_range K v r x (Scheme.Hom.mem_opensRange.mpr ⟨b,hb⟩)

end EPIPaperISexticProj.E0AlgebraicSpecialization
