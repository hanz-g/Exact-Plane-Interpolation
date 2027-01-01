import EPIPaperISexticOriginalCobleDVRSecondGlobalNativePrincipalRange
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeExceptionalGeneratorFirst

/-! Restrict the true original projected first section and the same
literal raw exceptional generator to the actual old g-arm. Both read
as their original coefficient reduction on the same first affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev p := originalCobleDVRSecondGlobalProjection K v
private abbrev i := originalCobleDVROldToFirst K v
private abbrev P := OriginalCobleDVRSecondCentralPairIndex K v
private abbrev V (r : P K v) := (originalCobleDVRSecondGlobalPrincipalOpen K v r.U r.tg).val
private abbrev W (r : P K v) := (originalCobleDVRSecondAffineOldOpen K v r.U).val
private abbrev hV (r : P K v) := originalCobleDVRSecondGlobalPrincipalOpen_old_g_preimage K v r

theorem original_Coble_old_ambient_over_actual_first :
    J K v ≫ p K v = i K v := by
  let x := originalCobleDVRSecondCentralOldInclusion K v
  let c := originalCobleDVRSecondCentralToGlobal K v
  let r := originalCobleDVRSecondCentralToOld K v
  change (x ≫ c) ≫ p K v = i K v
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => x ≫ z) (originalCobleDVRSecondCentralOverOld_cartesian K v).w).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun z => z ≫ i K v) (originalCobleDVRSecondCentralOldInclusion_over_old K v)).trans
          (Category.id_comp _))))

theorem original_Coble_old_native_projected_first_section_reduction
    (r : P K v) (s : Γ(originalCobleDVRFirstGlued K v,r.U.val)) :
    let hp := original_Coble_second_principal_chart_over_actual_first_affine K v r.U r.tg
    (J K v).appLE (V K v r) (W K v r) (hV K v r).ge
      ((p K v).appLE r.U.val (V K v r) hp s) =
        originalCobleDVRSecondAffineReduction K v r.U s := by
  let hp := original_Coble_second_principal_chart_over_actual_first_affine K v r.U r.tg
  let hJ : W K v r ≤ (J K v) ⁻¹ᵁ V K v r := (hV K v r).ge
  let h : W K v r ≤ (J K v ≫ p K v) ⁻¹ᵁ r.U.val := hJ.trans ((J K v).preimage_mono hp)
  let hi : W K v r ≤ (i K v) ⁻¹ᵁ r.U.val := le_rfl
  have hc := Scheme.Hom.appLE_comp_appLE (J K v) (p K v) r.U.val (V K v r) (W K v r) hp hJ
  have he := Scheme.Hom.congr_appLE _ (original_Coble_old_ambient_over_actual_first K v) r.U.val (W K v r) h hi
  have ha : (i K v).appLE r.U.val (W K v r) hi = (i K v).app r.U.val :=
    ((i K v).app_eq_appLE (U := r.U.val)).symm
  exact ConcreteCategory.congr_hom (hc.trans (he.trans ha)) s

theorem original_Coble_old_native_W_generator_is_reduced_g_power
    (r : P K v) (q : ℕ) :
    (J K v).appLE (V K v r) (W K v r) (hV K v r).ge
      (originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v r.U r.tg q) =
        (originalCobleDVRSecondAffineReduction K v r.U r.tg.val)^q := by
  let hp := original_Coble_second_principal_chart_over_actual_first_affine K v r.U r.tg
  let hJ := (hV K v r).ge
  let m := (J K v).appLE (V K v r) (W K v r) hJ
  have h₀ := originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator_is_first_power K v r.U r.tg q
  have h₁ := original_Coble_old_native_projected_first_section_reduction K v r r.tg.val
  exact (congrArg m.hom h₀).trans
    ((map_pow m.hom ((p K v).appLE r.U.val (V K v r) hp r.tg.val) q).trans
      (congrArg (· ^ q) h₁))

end EPIPaperISexticProj.E0AlgebraicSpecialization
