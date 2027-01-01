import EPIPaperISexticOriginalCobleDVRSecondOriginalOldBranchRing
import EPIPaperICobleSecondOldPunctureClosure

/-! Feed the genuine old quotient map and genuine coefficient
reduction into the already checked native puncture closure theorem.
No new saturation argument or replacement affine old base. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :=
  actualReesChart (J K v U) t
private abbrev V (U : (F K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v U

theorem originalCobleDVRSecondOldPunctureKernel_eq_oldAffineQuotientKernel
    (U : (F K v).affineOpens) (tg tτ : actualReesIndex (J K v U))
    (hτ : tτ.val = originalCobleDVRSecondAffineTau K v U)
    (hReg : ∀ y : Γ(F K v,U.val),
      tg.val * y ∈ Ideal.span (Set.singleton tτ.val) → y ∈ Ideal.span (Set.singleton tτ.val))
    (φ : B K v U tg →+* Γ(OriginalCobleGluedOldArm K,(V K v U).val))
    (hφSurj : Function.Surjective φ)
    (hφKer : φ.ker = Ideal.span (Set.singleton (reesChartRatio (J K v U) tg tτ)))
    (hφCoeff : ∀ x : Γ(F K v,U.val), φ (algebraMap Γ(F K v,U.val) (B K v U tg) x) =
      originalCobleDVRSecondAffineReduction K v U x) :
    (nativeSecondOldPunctureRingHom (J K v U) tg tτ).ker = φ.ker := by
  let A := Γ(F K v,U.val)
  let B₀ := B K v U tg
  let Aold := Γ(OriginalCobleGluedOldArm K,(V K v U).val)
  let r : A →+* Aold := originalCobleDVRSecondAffineReduction K v U
  let s : Ideal B₀ := Ideal.span (Set.singleton (reesChartRatio (J K v U) tg tτ))
  let q : Ideal A := Ideal.span (Set.singleton tτ.val)
  have hQ : r.ker = q :=
    (originalCobleDVRSecondAffineReduction_kernel K v U).trans
      (congrArg (fun x : A => Ideal.span (Set.singleton x)) hτ.symm)
  have hS : Function.Surjective r := originalCobleDVRSecondAffineReduction_surjective K v U
  let i : B₀ ⧸ s ≃+* Aold :=
    (Ideal.quotEquivOfEq hφKer.symm).trans (φ.quotientKerEquivOfSurjective hφSurj)
  let j : A ⧸ q ≃+* Aold :=
    (Ideal.quotEquivOfEq hQ.symm).trans (r.quotientKerEquivOfSurjective hS)
  have hi (x : B₀) : i (Ideal.Quotient.mk s x) = φ x := by
    let e₁ : B₀ ⧸ s ≃+* B₀ ⧸ φ.ker := Ideal.quotEquivOfEq hφKer.symm
    let e₂ : B₀ ⧸ φ.ker ≃+* Aold := φ.quotientKerEquivOfSurjective hφSurj
    have h₁ : e₁ (Ideal.Quotient.mk s x) = Ideal.Quotient.mk φ.ker x :=
      Ideal.quotEquivOfEq_mk hφKer.symm x
    have h₂ : e₂ (Ideal.Quotient.mk φ.ker x) = φ x :=
      RingHom.quotientKerEquivOfSurjective_apply_mk hφSurj x
    exact (congrArg e₂ h₁).trans h₂
  have hj (x : A) : j (Ideal.Quotient.mk q x) = r x := by
    simp only [j, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  let E : B₀ ⧸ s ≃+* A ⧸ q := i.trans j.symm
  have hE (x : A) :
      E (Ideal.Quotient.mk s (algebraMap A B₀ x)) = Ideal.Quotient.mk q x := by
    apply j.injective
    change j (j.symm (i (Ideal.Quotient.mk s (algebraMap A B₀ x)))) = j (Ideal.Quotient.mk q x)
    exact (j.apply_symm_apply _).trans
      ((hi _).trans ((hφCoeff x).trans (hj x).symm))
  exact (nativeSecondOldPuncture_closureKer (J K v U) tg tτ hReg E hE).trans hφKer.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
