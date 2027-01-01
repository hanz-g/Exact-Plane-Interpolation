import EPIPaperISexticOriginalCobleDVRSecondOriginalCentralUnionAndSeam

/-! Actual old component in the original global second total family,
not merely its ideal in the central fibre. Its ideal is the true
kernel of the original old inclusion, locally (τ/g) on every actual
g pair and unit on every actual τ pair. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (r : OriginalCobleDVRSecondCentralPairIndex K v) (t : actualReesIndex (J K v r.U)) :=
  CommRingCat.of (actualReesChart (J K v r.U) t)
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev x := originalCobleDVRSecondOldClosureToCentral K v
private abbrev o := originalCobleDVRSecondOldClosureToOriginal K v
private abbrev old := originalCobleDVRSecondCentralOldInclusion K v
private abbrev specIdeal (A : CommRingCat.{u}) (I : Ideal A) : (Spec A).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom)

abbrev originalCobleDVRSecondActualOldAmbientInclusion := old K v ≫ c K v

abbrev originalCobleDVRSecondActualOldAmbientIdeal : (Y K v).IdealSheafData :=
  (originalCobleDVRSecondActualOldAmbientInclusion K v).ker

theorem original_coble_actual_old_ambient_ideal_eq_canonical_old_closure :
    originalCobleDVRSecondActualOldAmbientIdeal K v = (x K v ≫ c K v).ker := by
  let _ : IsIso (o K v) := originalCobleDVRSecondOldClosureToOriginal_isIso K v
  change ((inv (o K v) ≫ x K v) ≫ c K v).ker = _
  rw [Category.assoc,Scheme.Hom.ker_comp_of_isIso]

theorem original_coble_actual_old_ambient_ideal_on_g_pair
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    (originalCobleDVRSecondActualOldAmbientIdeal K v).comap (a K v r.U r.tg) =
      specIdeal (B K v r r.tg)
        (Ideal.span (Set.singleton (reesChartRatio (J K v r.U) r.tg r.tτ))) := by
  have hI₀ : J K v r.U = seamPairIdeal r.tτ.val r.tg.val := r.pair
  have hI : J K v r.U = seamPairIdeal r.tg.val r.tτ.val :=
    hI₀.trans (seamPairIdeal_symm _ _)
  obtain ⟨φ,hs,hk,hc⟩ := originalCobleDVRSecondOldBranchRing_of_actualPair K v
    r.U r.tg r.tτ r.domain r.tau_eq hI r.tau_regular
  exact (congrArg (fun I : (Y K v).IdealSheafData => I.comap (a K v r.U r.tg))
    (original_coble_actual_old_ambient_ideal_eq_canonical_old_closure K v)).trans
    ((originalCobleDVRSecondOldClosure_on_g_chart K v r.U r.tg r.tτ r.tau_eq r.g_regular φ hs hk hc).trans
      ((Scheme.Hom.ker_Spec_map (CommRingCat.ofHom φ)).trans (congrArg (specIdeal (B K v r r.tg)) hk)))

theorem original_coble_actual_old_ambient_ideal_on_tau_pair
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    (originalCobleDVRSecondActualOldAmbientIdeal K v).comap (a K v r.U r.tτ) = ⊤ :=
  (congrArg (fun I : (Y K v).IdealSheafData => I.comap (a K v r.U r.tτ))
    (original_coble_actual_old_ambient_ideal_eq_canonical_old_closure K v)).trans
    (originalCobleDVRSecondOldClosure_on_tau_chart_is_empty K v r.U r.tτ r.tau_eq)

end EPIPaperISexticProj.E0AlgebraicSpecialization
