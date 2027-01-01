import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientIdealNativePairs
import EPIPaperISexticOriginalCobleDVRSecondGChartActualQuotient
import EPIActualAffineOpenSpecRingSpan

/-! On the entire actual original second total family the original
old component ideal is regular-principal. The local g-arm generator
is the literal ratio τ/g. The τ arm and the complement of the
coefficient fibre miss the old component. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII TopologicalSpace Opposite
open EPIPaperI.CobleSecondBlowupChart Scheme.IdealSheafData
open EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (r : OriginalCobleDVRSecondCentralPairIndex K v) := CommRingCat.of (actualReesChart (J K v r.U) r.tg)
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev x := originalCobleDVRSecondCentralOldInclusion K v
private abbrev X := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev g (r : OriginalCobleDVRSecondCentralPairIndex K v) := a K v r.U r.tg
private abbrev τ (r : OriginalCobleDVRSecondCentralPairIndex K v) := a K v r.U r.tτ
private abbrev z (r : OriginalCobleDVRSecondCentralPairIndex K v) : B K v r :=
  reesChartRatio (J K v r.U) r.tg r.tτ

local instance g_open (r : OriginalCobleDVRSecondCentralPairIndex K v) : IsOpenImmersion (g K v r) :=
  originalCobleDVRSecondAmbientPairChart_isOpenImmersion K v (Sum.inr (r,true))
local instance tau_open (r : OriginalCobleDVRSecondCentralPairIndex K v) : IsOpenImmersion (τ K v r) :=
  originalCobleDVRSecondAmbientPairChart_isOpenImmersion K v (Sum.inr (r,false))

abbrev originalCobleDVRSecondOldAmbientGPairAffineOpen
    (r : OriginalCobleDVRSecondCentralPairIndex K v) : (Y K v).affineOpens :=
  ⟨(g K v r).opensRange,isAffineOpen_opensRange (g K v r)⟩

theorem original_coble_actual_old_ambient_g_pair_regular_equation
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    let U := originalCobleDVRSecondOldAmbientGPairAffineOpen K v r
    ∃ V : Γ(Y K v,U.val), IsRegular V ∧
      (X K v).ideal U = Ideal.span (Set.singleton V) ∧
      ∀ h : (⊤ : (Spec (B K v r)).Opens) ≤ (g K v r) ⁻¹ᵁ U.val,
        (Scheme.ΓSpecIso (B K v r)).hom ((g K v r).appLE U.val ⊤ h V) = z K v r := by
  let U := originalCobleDVRSecondOldAmbientGPairAffineOpen K v r
  let hTop : (⊤ : (Spec (B K v r)).Opens) ≤ (g K v r) ⁻¹ᵁ U.val :=
    (g K v r).preimage_opensRange.ge
  let e := actualAffineOpenSpecRead (g K v r) U.val rfl hTop
  let V := e.symm (z K v r)
  have hReg : IsRegular (z K v r) :=
    (Commute.isRegular_iff (fun x : B K v r => mul_comm (z K v r) x)).mpr
      (original_Coble_second_g_chart_ratio_isLeftRegular K v r)
  have hV : IsRegular V := by
    apply (Commute.isRegular_iff (fun x : Γ(Y K v,U.val) => mul_comm V x)).mpr
    intro a b h
    apply e.injective
    apply hReg.left
    have h' := congrArg e h
    have hE : e V = z K v r := e.apply_symm_apply (z K v r)
    simpa only [map_mul,hE] using h'
  have hI : (X K v).ideal U = Ideal.span (Set.singleton V) :=
    actual_affine_open_ideal_span_from_native_Spec (g K v r) U rfl hTop (X K v) (z K v r)
      (original_coble_actual_old_ambient_ideal_on_g_pair K v r)
  exact ⟨V,hV,hI,fun h =>
    (actual_affine_open_Spec_read_apply (g K v r) U.val rfl h V).symm.trans
      (e.apply_symm_apply (z K v r))⟩

private theorem unit_region_has_regular_principal (y : Y K v) (hy : y ∈ (X K v).support.compl) :
    ∃ U : (Y K v).affineOpens, y ∈ U.val ∧
      ∃ V : Γ(Y K v,U.val), IsRegular V ∧ (X K v).ideal U = Ideal.span (Set.singleton V) := by
  obtain ⟨V,hVa,hV,hVS⟩ := exists_isAffineOpen_mem_and_subset hy
  let A : (Y K v).affineOpens := ⟨V,hVa⟩
  have hOne : (1 : Γ(Y K v,V)) ∈ (X K v).sections V :=
    (one_mem_sections_iff_le_support_compl (X K v) V).mpr hVS
  have hs : (X K v).sections V = ⊤ := Ideal.eq_top_of_isUnit_mem _ hOne isUnit_one
  exact ⟨A,hV,1,isRegular_one,((X K v).sections_eq_ideal A).symm.trans
    (hs.trans Ideal.span_singleton_one.symm)⟩

theorem original_coble_actual_old_ambient_ideal_regular_principal_everywhere
    (y : Y K v) :
    ∃ U : (Y K v).affineOpens, y ∈ U.val ∧
      ∃ V : Γ(Y K v,U.val), IsRegular V ∧ (X K v).ideal U = Ideal.span (Set.singleton V) := by
  let f := originalCobleDVRSecondAmbientPairChart K v
  have hy : y ∈ ⨆ i, (f i).opensRange :=
    (originalCobleDVRSecondAmbientPairChart_iSup K v).ge (Opens.mem_top y)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
  cases i with
  | inl b =>
    let U := originalCobleDVRSecondOffCoefficientFibre K v
    have hi' : y ∈ U.ι.opensRange := hi
    obtain ⟨w,hw⟩ := Scheme.Hom.mem_opensRange.mp hi'
    have hU : y ∈ U := (congrArg (fun q : Y K v => q ∈ U) hw).mp w.property
    have hD : (c K v).ker ≤ X K v := Scheme.Hom.le_ker_comp (x K v) (c K v)
    exact unit_region_has_regular_principal K v y (fun h => hU (support_antitone hD h))
  | inr rb =>
    rcases rb with ⟨r,b⟩
    cases b with
    | false =>
      have hi' : y ∈ (τ K v r).opensRange := hi
      obtain ⟨w,hw⟩ := Scheme.Hom.mem_opensRange.mp hi'
      have hp : (τ K v r) ⁻¹ᵁ (X K v).support.compl = ⊤ :=
        (comap_eq_top_iff (X K v) (τ K v r)).mp
          (original_coble_actual_old_ambient_ideal_on_tau_pair K v r)
      have hW : w ∈ (τ K v r) ⁻¹ᵁ (X K v).support.compl := hp.ge (Opens.mem_top w)
      exact unit_region_has_regular_principal K v y
        ((congrArg (fun q : Y K v => q ∈ (X K v).support.compl) hw).mp hW)
    | true =>
      obtain ⟨V,hReg,hI,_⟩ := original_coble_actual_old_ambient_g_pair_regular_equation K v r
      exact ⟨originalCobleDVRSecondOldAmbientGPairAffineOpen K v r,hi,V,hReg,hI⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
