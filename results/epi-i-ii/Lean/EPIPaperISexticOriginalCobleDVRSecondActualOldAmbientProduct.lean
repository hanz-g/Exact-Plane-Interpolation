import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientIdealNativePairs
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The actual original central fibre is the Cartier product of its
two original ambient component ideals. This is a product identity
(not only their known intersection), proved on the actual original
g/τ native cover and the complement of the coefficient fibre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart Scheme.IdealSheafData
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
private abbrev w := originalCobleDVRSecondGlobalWToSecond K v
private abbrev W := (w K v).ker
private abbrev X := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev specIdeal (A : CommRingCat.{u}) (I : Ideal A) : (Spec A).IdealSheafData :=
  ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom)

private theorem specIdeal_mul (A : CommRingCat.{u}) (P Q : Ideal A) :
    specIdeal A P * specIdeal A Q = specIdeal A (P*Q) :=
  (ofIdealTop_mul _ _).symm.trans
    (congrArg ofIdealTop (Ideal.map_mul (Scheme.ΓSpecIso A).inv.hom P Q).symm)

private theorem actual_g_pair_component_product
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    (X K v).comap (a K v r.U r.tg) * (W K v).comap (a K v r.U r.tg) =
      (c K v).ker.comap (a K v r.U r.tg) := by
  let A := Γ(F K v,r.U.val)
  let C := B K v r
  let g : C := algebraMap A C r.tg.val
  let z : C := reesChartRatio (J K v r.U) r.tg r.tτ
  let τ : C := originalCobleDVRSecondGlobalDegreeOneCoeff K v r.U r.tg (PowerSeries.X : PowerSeries K)
  have hX : (X K v).comap (a K v r.U r.tg) = specIdeal C (Ideal.span (Set.singleton z)) :=
    original_coble_actual_old_ambient_ideal_on_g_pair K v r
  have hW : (W K v).comap (a K v r.U r.tg) = specIdeal C (Ideal.span (Set.singleton g)) :=
    originalCobleDVRSecondGlobalW_ideal_on_degreeOne K v r.U r.tg
  have hC : (c K v).ker.comap (a K v r.U r.tg) = specIdeal C (Ideal.span (Set.singleton τ)) :=
    originalCobleDVRSecondGlobalCentral_ideal_on_degreeOne K v r.U r.tg
  have hMul : g*z = τ :=
    (cobleSecondNativeChart_ratio_relation (J K v r.U) r.tg r.tτ).trans
      (congrArg (algebraMap A C) r.tau_eq)
  exact (congrArg₂ (· * ·) hX hW).trans ((specIdeal_mul C _ _).trans
    ((congrArg (specIdeal C) (Ideal.span_singleton_mul_span_singleton z g)).trans
      ((congrArg (fun b : C => specIdeal C (Ideal.span (Set.singleton b)))
        ((mul_comm z g).trans hMul)).trans hC.symm)))

private theorem actual_tau_pair_component_product (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    (X K v).comap (a K v r.U r.tτ) * (W K v).comap (a K v r.U r.tτ) =
      (c K v).ker.comap (a K v r.U r.tτ) := by
  rw [original_coble_actual_old_ambient_ideal_on_tau_pair K v r,← one_eq_top,one_mul]
  exact (originalCobleDVRSecondGlobalCentral_on_tau_chart_eq_W K v r.U r.tτ r.tau_eq).symm

private theorem actual_off_coefficient_component_product :
    let U := originalCobleDVRSecondOffCoefficientFibre K v
    (X K v).comap U.ι * (W K v).comap U.ι = (c K v).ker.comap U.ι := by
  let U := originalCobleDVRSecondOffCoefficientFibre K v
  have hC : (c K v).ker.comap U.ι = ⊤ :=
    (comap_eq_top_iff (c K v).ker U.ι).mpr
      ((congrArg (fun V => U.ι ⁻¹ᵁ V) (Scheme.Opens.opensRange_ι U).symm).trans
        (Scheme.Hom.preimage_opensRange U.ι))
  have hX : (c K v).ker ≤ X K v := Scheme.Hom.le_ker_comp (x K v) (c K v)
  let i := originalCobleDVRSecondGlobalWToCentral K v
  have hW : (c K v).ker ≤ W K v :=
    (Scheme.Hom.le_ker_comp i (c K v)).trans_eq
      (congrArg Scheme.Hom.ker (originalCobleDVRSecondGlobalWToCentral_over_ambient K v))
  have hx : (X K v).comap U.ι = ⊤ := le_antisymm le_top
    (hC ▸ comap_mono U.ι hX)
  have hw : (W K v).comap U.ι = ⊤ := le_antisymm le_top
    (hC ▸ comap_mono U.ι hW)
  change (X K v).comap U.ι * (W K v).comap U.ι = (c K v).ker.comap U.ι
  rw [hx,hw,hC,← one_eq_top,one_mul]

theorem original_coble_actual_old_and_W_ambient_ideal_product_is_tau :
    X K v * W K v = (c K v).ker := by
  let f := originalCobleDVRSecondAmbientPairChart K v
  apply ext_of_comap_iSup_opensRange_eq_top f (originalCobleDVRSecondAmbientPairChart_iSup K v)
  intro b
  rw [comap_mul]
  cases b with
  | inl u => exact actual_off_coefficient_component_product K v
  | inr rb =>
    rcases rb with ⟨r,b⟩
    cases b with
    | false => exact actual_tau_pair_component_product K v r
    | true => exact actual_g_pair_component_product K v r

end EPIPaperISexticProj.E0AlgebraicSpecialization
