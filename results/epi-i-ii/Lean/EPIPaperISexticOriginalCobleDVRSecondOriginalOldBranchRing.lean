import EPIPaperISexticOriginalCobleDVRSecondCenterAffinePair
import EPIPaperICobleSecondOldRatioQuotient

/-! A native g-chart maps onto the actual sections of the old first
fibre, over its original affine reduction, with the exact ratio
kernel. This consumes the already verified native ordinary quotient
and residue quotient, without a second model of the old component. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial

universe u

private theorem nativeChart_pairPresentation {A : Type u} [CommRing A] [IsDomain A]
    (I : Ideal A) (t s : actualReesIndex I)
    (h : I = seamPairIdeal t.val s.val)
    (hr : ∀ x : A, s.val * x ∈ Ideal.span (Set.singleton t.val) →
      x ∈ Ideal.span (Set.singleton t.val)) :
    ∃ E : (A[X] ⧸ seamRelationIdeal t.val s.val) ≃+* actualReesChart I t,
      (∀ a : A, E (Ideal.Quotient.mk _ (Polynomial.C a)) = algebraMap A (actualReesChart I t) a) ∧
      E (Ideal.Quotient.mk _ Polynomial.X) = reesChartRatio I t s := by
  generalize ha : t.val = a at h hr ⊢
  generalize hb : s.val = b at h hr ⊢
  have ha₀ : a ≠ 0 := ha ▸ t.property.2
  have hb₀ : b ≠ 0 := hb ▸ s.property.2
  subst I
  have ht : t = seamPairFirstIndex a b ha₀ := Subtype.ext ha
  have hs : s = seamPairSecondIndex a b hb₀ := Subtype.ext hb
  subst t
  subst s
  let e := seamPairQuotientNativeEquiv a b ha₀ hr
  have he (c : A) : e (Ideal.Quotient.mk _ (Polynomial.C c)) = seamNativeEval a b (Polynomial.C c) := by
    simp only [e, seamPairQuotientNativeEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
    rfl
  exact ⟨e,fun c => (he c).trans ((seamNativeEval a b).commutes c),
    seamNativeQuotient_mkX a b ha₀ hb₀ hr⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

theorem originalCobleDVRSecondOldBranchRing_of_actualPair
    (U : (F K v).affineOpens) (tg tτ : actualReesIndex (I K v U))
    (hD : IsDomain Γ(F K v,U.val))
    (hτ : tτ.val = originalCobleDVRSecondAffineTau K v U)
    (hI : I K v U = seamPairIdeal tg.val tτ.val)
    (hReg : ∀ y : Γ(F K v,U.val),
      tτ.val * y ∈ Ideal.span (Set.singleton tg.val) → y ∈ Ideal.span (Set.singleton tg.val)) :
    let A := Γ(F K v,U.val)
    let B := actualReesChart (I K v U) tg
    let V := originalCobleDVRSecondAffineOldOpen K v U
    ∃ φ : B →+* Γ(OriginalCobleGluedOldArm K,V.val),
      Function.Surjective φ ∧
      φ.ker = Ideal.span (Set.singleton (reesChartRatio (I K v U) tg tτ)) ∧
      ∀ x : A, φ (algebraMap A B x) = originalCobleDVRSecondAffineReduction K v U x := by
  let A := Γ(F K v,U.val)
  let _ : IsDomain A := hD
  let J := I K v U
  let B := actualReesChart J tg
  let V := originalCobleDVRSecondAffineOldOpen K v U
  let r : A →+* Γ(OriginalCobleGluedOldArm K,V.val) := originalCobleDVRSecondAffineReduction K v U
  let H := Ideal.span (Set.singleton (reesChartRatio J tg tτ))
  let M : Ideal A := Ideal.span (Set.singleton tτ.val)
  obtain ⟨E,hC,hX⟩ := nativeChart_pairPresentation J tg tτ hI hReg
  obtain ⟨e,he⟩ := nativeSecondOldRatioQuotient_overCut J tg tτ E hC hX
  have hm : r.ker = M :=
    (originalCobleDVRSecondAffineReduction_kernel K v U).trans
      (congrArg (fun n : A => Ideal.span (Set.singleton n)) hτ.symm)
  have hs : Function.Surjective r := originalCobleDVRSecondAffineReduction_surjective K v U
  let i : A ⧸ M ≃+* Γ(OriginalCobleGluedOldArm K,V.val) :=
    (Ideal.quotEquivOfEq hm.symm).trans (r.quotientKerEquivOfSurjective hs)
  have hi (x : A) : i (Ideal.Quotient.mk M x) = r x := by
    simp only [i, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  let E₀ : B ⧸ H ≃+* Γ(OriginalCobleGluedOldArm K,V.val) := e.trans i
  let φ : B →+* Γ(OriginalCobleGluedOldArm K,V.val) := E₀.toRingHom.comp (Ideal.Quotient.mk H)
  have hker : φ.ker = H :=
    (RingHom.ker_comp_of_injective (Ideal.Quotient.mk H) E₀.injective).trans Ideal.mk_ker
  refine ⟨φ,E₀.surjective.comp Ideal.Quotient.mk_surjective,hker,?_⟩
  intro x
  exact (congrArg i (he x)).trans (hi x)

end EPIPaperISexticProj.E0AlgebraicSpecialization
