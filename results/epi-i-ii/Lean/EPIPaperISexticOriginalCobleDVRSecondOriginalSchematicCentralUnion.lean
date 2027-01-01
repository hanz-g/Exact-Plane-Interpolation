import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs
import EPIPaperISexticOriginalCobleDVRSecondGlobalOldClosureNativeComponents
import EPIPaperISexticOriginalCobleDVRSecondOriginalCentralUnionKernelTransport
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! The whole original coefficient fibre is the schematic union of the canonical old closure and
the one actual W. This does not identify the canonical closure with its original-old projection;
that is a separate geometric isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII TopologicalSpace
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev x := originalCobleDVRSecondOldClosureToCentral K v
private abbrev w := originalCobleDVRSecondGlobalWToSecond K v
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v

private theorem central_pair_g_intersection
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    ((x K v ≫ c K v).ker.comap (a K v r.U r.tg)) ⊓
      (w K v).ker.comap (a K v r.U r.tg) = (c K v).ker.comap (a K v r.U r.tg) := by
  let U := r.U
  let tg := r.tg
  let tτ := r.tτ
  have hI₀ : J K v U = seamPairIdeal tτ.val tg.val := r.pair
  have hI : J K v U = seamPairIdeal tg.val tτ.val := hI₀.trans (seamPairIdeal_symm _ _)
  obtain ⟨φ,hs,hk,hc⟩ := originalCobleDVRSecondOldBranchRing_of_actualPair K v U tg tτ
    r.domain r.tau_eq hI r.tau_regular
  have hX := originalCobleDVRSecondOldClosure_on_g_chart K v U tg tτ r.tau_eq r.g_regular φ hs hk hc
  have hW := originalCobleDVRSecondGlobalCentral_on_g_chart_intersection K v U tg tτ
    r.domain r.tau_eq hI r.tau_regular (CommRingCat.ofHom φ) hk
  exact (inf_comm _ _).trans ((congrArg₂ (· ⊓ ·) rfl hX).trans hW)

private theorem central_pair_tau_intersection
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    ((x K v ≫ c K v).ker.comap (a K v r.U r.tτ)) ⊓
      (w K v).ker.comap (a K v r.U r.tτ) = (c K v).ker.comap (a K v r.U r.tτ) := by
  have hX := originalCobleDVRSecondOldClosure_on_tau_chart_is_empty K v r.U r.tτ r.tau_eq
  have hW := originalCobleDVRSecondGlobalCentral_on_tau_chart_eq_W K v r.U r.tτ r.tau_eq
  exact (congrArg₂ (· ⊓ ·) hX rfl).trans ((top_inf_eq _).trans hW.symm)

private theorem ambient_off_coefficient_intersection :
    let O := originalCobleDVRSecondOffCoefficientFibre K v
    ((x K v ≫ c K v).ker.comap O.ι) ⊓ (w K v).ker.comap O.ι = (c K v).ker.comap O.ι := by
  let O := originalCobleDVRSecondOffCoefficientFibre K v
  have hC : (c K v).ker.comap O.ι = ⊤ :=
    (Scheme.IdealSheafData.comap_eq_top_iff (c K v).ker O.ι).mpr
      ((congrArg (fun U => O.ι ⁻¹ᵁ U) (Scheme.Opens.opensRange_ι O).symm).trans
        (Scheme.Hom.preimage_opensRange O.ι))
  have hX : (c K v).ker ≤ (x K v ≫ c K v).ker := Scheme.Hom.le_ker_comp (x K v) (c K v)
  let iW := originalCobleDVRSecondGlobalWToCentral K v
  have hComp : iW ≫ c K v = w K v := originalCobleDVRSecondGlobalWToCentral_over_ambient K v
  have hKer : (iW ≫ c K v).ker = (w K v).ker := congrArg Scheme.Hom.ker hComp
  have hW : (c K v).ker ≤ (w K v).ker :=
    (Scheme.Hom.le_ker_comp iW (c K v)).trans_eq hKer
  exact le_antisymm (hC.symm ▸ le_top)
    (le_inf (Scheme.IdealSheafData.comap_mono O.ι hX) (Scheme.IdealSheafData.comap_mono O.ι hW))

theorem originalCobleDVRSecond_ambient_old_and_W_intersection :
    (x K v ≫ c K v).ker ⊓ (w K v).ker = (c K v).ker := by
  let f := originalCobleDVRSecondAmbientPairChart K v
  apply Scheme.IdealSheafData.ext_of_comap_iSup_opensRange_eq_top f
    (originalCobleDVRSecondAmbientPairChart_iSup K v)
  intro b
  rw [Scheme.IdealSheafData.comap_inf_of_isOpenImmersion]
  cases b with
  | inl u => exact ambient_off_coefficient_intersection K v
  | inr rb =>
    rcases rb with ⟨r,b⟩
    cases b with
    | false => exact central_pair_tau_intersection K v r
    | true => exact central_pair_g_intersection K v r

theorem originalCobleDVRSecond_central_is_schematic_union :
    (x K v).ker ⊓ (originalCobleDVRSecondGlobalWToCentral K v).ker = ⊥ :=
  (originalCobleDVRSecond_central_union_iff_ambient_kernel_intersection K v).mpr
    (originalCobleDVRSecond_ambient_old_and_W_intersection K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
