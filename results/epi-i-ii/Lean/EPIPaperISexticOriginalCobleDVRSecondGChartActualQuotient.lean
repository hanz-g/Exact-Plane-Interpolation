import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs
import EPIPaperISexticOriginalCobleDVRSecondOriginalOldBranchRing
import EPIPaperISexticOriginalCobleDVRFirstExceptionalRegularPair

/-! The exact ring of the true second g chart modulo the actual ratio
τ/g, compared to the first affine chart modulo its actual parameter.
The equivalence fixes every first-family coefficient after quotienting. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev A (r : OriginalCobleDVRSecondCentralPairIndex K v) : Type u :=
  Γ(originalCobleDVRFirstGlued K v,r.U.val)
private abbrev J (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  (originalCobleDVRSecondCenter K v).ideal r.U
private abbrev B (r : OriginalCobleDVRSecondCentralPairIndex K v) : Type u :=
  actualReesChart (J K v r) r.tg
private abbrev t (r : OriginalCobleDVRSecondCentralPairIndex K v) : A K v r :=
  originalCobleDVRSecondAffineTau K v r.U
private abbrev q (r : OriginalCobleDVRSecondCentralPairIndex K v) : B K v r :=
  reesChartRatio (J K v r) r.tg r.tτ
private abbrev Aold (r : OriginalCobleDVRSecondCentralPairIndex K v) : Type u :=
  Γ(OriginalCobleGluedOldArm K,(originalCobleDVRSecondAffineOldOpen K v r.U).val)

theorem original_Coble_second_g_chart_ratio_isLeftRegular
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    IsLeftRegular (reesChartRatio ((originalCobleDVRSecondCenter K v).ideal r.U) r.tg r.tτ) := by
  let C := B K v r
  let D := A K v r
  let _ : IsDomain D := r.domain
  let S := Localization.Away r.tg.val
  let _ : IsDomain S := IsLocalization.Away.isDomain S r.tg.property.2
  let H := (J K v r).affineBlowup r.tg.val S
  let e := reesActualChartToAffineBlowup (J K v r) r.tg
  let f : C →ₐ[D] S := H.val.comp e.toAlgHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let _ : IsDomain C := Function.Injective.isDomain f.toRingHom hf
  have hi : Function.Injective (algebraMap D S) :=
    IsLocalization.injective (S := S) (powers_le_nonZeroDivisors_of_noZeroDivisors r.tg.property.2)
  let ψ : D →+* C := algebraMap D C
  have hr : ψ r.tg.val * q K v r = ψ r.tτ.val :=
    cobleSecondNativeChart_ratio_relation (J K v r) r.tg r.tτ
  have hn : q K v r ≠ 0 := by
    intro h
    have h0 : ψ r.tτ.val = 0 := hr.symm.trans
      ((congrArg (fun z : C => ψ r.tg.val * z) h).trans (mul_zero _))
    have hS : f (ψ r.tτ.val) = 0 :=
      (congrArg f h0).trans (map_zero f)
    have ht : algebraMap D S r.tτ.val = 0 := (f.commutes r.tτ.val).symm.trans hS
    exact r.tτ.property.2 (hi (ht.trans (map_zero (algebraMap D S)).symm))
  exact (IsRegular.of_ne_zero hn).left

theorem original_Coble_second_g_chart_ratio_quotient_reads_first_tau
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    let C := actualReesChart ((originalCobleDVRSecondCenter K v).ideal r.U) r.tg
    let D := Γ(originalCobleDVRFirstGlued K v,r.U.val)
    let V := reesChartRatio ((originalCobleDVRSecondCenter K v).ideal r.U) r.tg r.tτ
    let T := originalCobleDVRSecondAffineTau K v r.U
    ∃ E : (C ⧸ Ideal.span (Set.singleton V)) ≃+* (D ⧸ Ideal.span (Set.singleton T)),
      ∀ x : D, E (Ideal.Quotient.mk (Ideal.span (Set.singleton V)) (algebraMap D C x)) =
        Ideal.Quotient.mk (Ideal.span (Set.singleton T)) x := by
  let C := B K v r
  let D := A K v r
  let O := Aold K v r
  let H : Ideal C := Ideal.span (Set.singleton (q K v r))
  let M : Ideal D := Ideal.span (Set.singleton (t K v r))
  have hJ : J K v r = seamPairIdeal r.tg.val r.tτ.val :=
    (show J K v r = seamPairIdeal r.tτ.val r.tg.val from r.pair).trans
      (seamPairIdeal_symm r.tτ.val r.tg.val)
  obtain ⟨φ,hs,hk,hc⟩ := originalCobleDVRSecondOldBranchRing_of_actualPair K v
    r.U r.tg r.tτ r.domain r.tau_eq hJ r.tau_regular
  let e₁ : C ⧸ H ≃+* C ⧸ φ.ker := Ideal.quotEquivOfEq hk.symm
  let e₂ : C ⧸ φ.ker ≃+* O := φ.quotientKerEquivOfSurjective hs
  let f : C ⧸ H ≃+* O := e₁.trans e₂
  let g : D ⧸ M ≃+* O := originalCobleDVRFirstTauQuotientReadback K v r.U
  refine ⟨f.trans g.symm,?_⟩
  intro x
  let z : C := algebraMap D C x
  have h₁ : e₁ (Ideal.Quotient.mk H z) = Ideal.Quotient.mk φ.ker z :=
    Ideal.quotEquivOfEq_mk hk.symm z
  have h₂ : e₂ (Ideal.Quotient.mk φ.ker z) = φ z :=
    RingHom.quotientKerEquivOfSurjective_apply_mk hs z
  have hF : f (Ideal.Quotient.mk H z) = φ z :=
    (congrArg e₂ h₁).trans h₂
  have hG : g (Ideal.Quotient.mk M x) = originalCobleDVRSecondAffineReduction K v r.U x :=
    original_Coble_first_tau_quotient_reads_exact_reduction K v r.U x
  change g.symm (f (Ideal.Quotient.mk H z)) = Ideal.Quotient.mk M x
  apply g.injective
  exact (g.apply_symm_apply _).trans (hF.trans ((hc x).trans hG.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
