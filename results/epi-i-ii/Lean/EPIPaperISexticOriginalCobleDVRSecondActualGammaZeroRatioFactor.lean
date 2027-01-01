import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs
import EPIPaperICobleSecondCrossingCentre

/-! The actual affine ring of the original old branch receives the
native zero of the opposite ratio, on every genuine regular pair.
No identification of a different model or image ideal as a module
is used. The two equalities are for the actual old map and centre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  (originalCobleDVRSecondCenter K v).ideal r.U
private abbrev B (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  actualReesChart (J K v r) r.tg
private abbrev Aold (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  Γ(OriginalCobleGluedOldArm K,(originalCobleDVRSecondAffineOldOpen K v r.U).val)
private abbrev D (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  Γ(F K v,r.U.val) ⧸ J K v r

theorem originalCobleDVRSecondGammaZeroRatio_factors_actual_old_chart
    (r : OriginalCobleDVRSecondCentralPairIndex K v)
    (φ : B K v r →+* Aold K v r) (hφ : Function.Surjective φ)
    (hker : φ.ker = Ideal.span (Set.singleton (reesChartRatio (J K v r) r.tg r.tτ)))
    (E : nativeExceptionalChartRing (J K v r) r.tg ≃+* (D K v r)[X])
    (he : ∀ c : D K v r, E (nativeExceptionalChartBase (J K v r) r.tg c) = Polynomial.C c)
    (heX : E (nativeExceptionalChartQuotient (J K v r) r.tg
      (reesChartRatio (J K v r) r.tg r.tτ)) = Polynomial.X) :
    let α : nativeExceptionalChartRing (J K v r) r.tg →+* D K v r :=
      Polynomial.constantCoeff.comp E.toRingHom
    ∃ σ : Aold K v r →+* D K v r,
      σ.comp φ = α.comp (nativeExceptionalChartQuotient (J K v r) r.tg) ∧
      α.comp (nativeExceptionalChartBase (J K v r) r.tg) = RingHom.id (D K v r) := by
  let I := J K v r
  let t := r.tg
  let s := r.tτ
  let θ := nativeSecondCrossingCentreRingHom I t E
  have hθ : θ.ker =
      nativeExceptionalIdeal I t ⊔ Ideal.span (Set.singleton (reesChartRatio I t s)) :=
    nativeSecondCrossingCentreRingHom_ker I t s E heX
  have hle : φ.ker ≤ θ.ker := hker.le.trans (le_sup_right.trans_eq hθ.symm)
  let σ := φ.liftOfSurjective hφ ⟨θ,hle⟩
  refine ⟨σ,φ.liftOfSurjective_comp hφ ⟨θ,hle⟩,?_⟩
  apply RingHom.ext
  intro z
  change Polynomial.constantCoeff (E (nativeExceptionalChartBase I t z)) = z
  exact (congrArg (Polynomial.constantCoeff (R := D K v r)) (he z)).trans Polynomial.coeff_C_zero

end EPIPaperISexticProj.E0AlgebraicSpecialization
