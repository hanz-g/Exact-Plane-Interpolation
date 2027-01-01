import EPIPaperISexticOriginalANormalizationSupport
import EPIPaperISexticActualAffineImageFinite
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! On the original A chart away from the same ten marks, the actual
normalization map is an isomorphism on a principal neighborhood of each
point. Local integral closedness is on the actual image ring. -/
noncomputable section

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The denominator is chosen for the given prime, from the annihilator of
the true normalization cokernel, not from an unrelated generic open. -/
theorem originalANormalization_awayMap_bijective_offMarks
    (p : PrimeSpectrum (AffineImageRing K)) (hp : p ∉ Set.range (imagePoint K)) :
    ∃ d : AffineImageRing K, d ∉ p.asIdeal ∧
      Function.Bijective (Localization.awayMap (actualImageFactorRing K) d) := by
  let R := AffineImageRing K
  let C := OriginalANormalizationCokernelR K
  let f := actualImageFactorRing K
  let _ : Module.Finite R (SrcA K) := actualImageFactorRing_finite K
  let _ : Module.Finite R C := inferInstanceAs
    (Module.Finite R (SrcA K ⧸ originalANormalizationRangeR K))
  have hn : ¬Module.annihilator R C ≤ p.asIdeal := by
    intro h
    have hs : p ∈ Module.support R C := Module.mem_support_iff_of_finite.mpr h
    exact hp ((congrArg (fun S : Set (PrimeSpectrum R) => p ∈ S)
      (originalANormalizationSupport K)).mp hs)
  obtain ⟨d, hAnn, hdp⟩ := not_le_iff_exists_mem_notMem.mp hn
  have hρ (b : SrcA K) : ∃ a : R, f a = f d * b := by
    let N := originalANormalizationRangeR K
    have hz : d • N.mkQ b = 0 := Module.mem_annihilator.mp hAnn (N.mkQ b)
    have hz' : N.mkQ (d • b) = 0 := (N.mkQ.map_smul d b).trans hz
    have hm : d • b ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hz'
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hm
    have hs : d • b = f d * b := Algebra.smul_def d b
    exact ⟨a, ha.trans hs⟩
  refine ⟨d, hdp, Localization.awayMap_injective_iff.mpr ?_,
    Localization.awayMap_surjective_iff.mpr ?_⟩
  · intro a ha
    have hzero : a = 0 := actualImageFactorRing_injective K (ha.trans (map_zero f).symm)
    exact ⟨0, by rw [pow_zero, one_mul, hzero]⟩
  · intro b
    obtain ⟨a, ha⟩ := hρ b
    exact ⟨a, 1, by simpa only [pow_one] using ha⟩

private theorem integrallyClosedAwayOfNonzero {R : Type u} [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] (d : R) (hd : d ≠ 0) :
    IsIntegrallyClosed (Localization.Away d) := by
  apply isIntegrallyClosed_of_isLocalization (Localization.Away d) (Submonoid.powers d)
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hd)

/-- All the remaining actual local rings on the original A chart are normal. -/
theorem originalAAffineLocal_isIntegrallyClosed_offMarks
    (p : PrimeSpectrum (AffineImageRing K)) (hp : p ∉ Set.range (imagePoint K)) :
    IsIntegrallyClosed (Localization.AtPrime p.asIdeal) := by
  let R := AffineImageRing K
  let B := SrcA K
  let f := actualImageFactorRing K
  obtain ⟨d, hdp, hbij⟩ := originalANormalization_awayMap_bijective_offMarks K p hp
  let S := Localization.Away d
  let T := Localization.Away (f d)
  let e : S ≃+* T := RingEquiv.ofBijective (Localization.awayMap f d) hbij
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain B := Function.Injective.isDomain (AChart_gm K).toRingHom (AChart_gm K).injective
  let _ : IsDomain R := Function.Injective.isDomain f (actualImageFactorRing_injective K)
  let _ : IsIntegrallyClosed (Localization.Away (Polynomial.X : Polynomial K)) :=
    integrallyClosedAwayOfNonzero Polynomial.X Polynomial.X_ne_zero
  let _ : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv (AChart_gm K).symm
  have hd : d ≠ 0 := fun h => hdp (h.symm ▸ p.asIdeal.zero_mem)
  have hfd : f d ≠ 0 := fun h =>
    hd (actualImageFactorRing_injective K (h.trans (map_zero f).symm))
  let _ : IsDomain S := Localization.Away.isDomain hd
  let _ : IsIntegrallyClosed T := integrallyClosedAwayOfNonzero (f d) hfd
  let _ : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv e.symm
  let q : Ideal S := p.asIdeal.map (algebraMap R S)
  have hdis : Disjoint (Submonoid.powers d : Set R) (p.asIdeal : Set R) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨n, rfl⟩ hm
    exact hdp (p.isPrime.mem_of_pow_mem n hm)
  let _ : q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers d) S p.asIdeal p.isPrime hdis
  let L := Localization.AtPrime q
  let _ : IsIntegrallyClosed L :=
    isIntegrallyClosed_of_isLocalization L q.primeCompl q.primeCompl_le_nonZeroDivisors
  have hcon : q.comap (algebraMap R S) = p.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) S p.isPrime hdis
  have hmon : (q.comap (algebraMap R S)).primeCompl = p.asIdeal.primeCompl := by
    ext r
    change (r ∉ q.comap (algebraMap R S)) ↔ r ∉ p.asIdeal
    rw [hcon]
  have hl : IsLocalization (q.comap (algebraMap R S)).primeCompl L :=
    IsLocalization.isLocalization_atPrime_localization_atPrime (M := Submonoid.powers d) q
  let _ : IsLocalization p.asIdeal.primeCompl L := by
    rw [← hmon]
    exact hl
  let g : Localization.AtPrime p.asIdeal ≃ₐ[R] L :=
    IsLocalization.algEquiv p.asIdeal.primeCompl _ _
  exact IsIntegrallyClosed.of_equiv g.symm.toRingEquiv

end EPIPaperISexticProj
