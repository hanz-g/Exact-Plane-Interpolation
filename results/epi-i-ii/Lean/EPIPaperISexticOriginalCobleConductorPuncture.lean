import EPIPaperISexticOriginalCobleAffineConductor
import EPIPaperISexticOriginalCobleActualPuncturedSexticIso
import EPIPaperISexticActualAffineImageFinite
import Mathlib.RingTheory.Localization.Away.Basic

/-! The principal open defined by a conductor generator is the *actual*
puncture of the original A chart. The original normalization comparison is
an isomorphism of the corresponding localization rings. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open scoped AlgebraicGeometry OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleConductorGenerator_sq_mem_span
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
    (hp : let F := (actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K)
      (OriginalCobleOldCoordinateCenter K).map F = Ideal.span {F t.val})
    {u : AffineImageRing K} (hu : u ∈ originalCobleAffineConductor K) :
    u^2 ∈ Ideal.span {originalCobleAffinePlaneQuotient K t.val} := by
  let q := originalCobleAffinePlaneQuotient K
  let f := actualImageFactorRing K
  let J := OriginalCobleOldCoordinateCenter K
  let I := originalCobleAffineConductor K
  let a := q t.val
  obtain ⟨i,hi⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) u
  have hiJ : i ∈ J := by
    have hmem : i ∈ (originalCobleAffineConductor K).comap (originalCobleAffinePlaneQuotient K) :=
      (show q i ∈ I from hi.symm ▸ hu)
    exact (congrArg (fun L : Ideal (Poly₂ K) => i ∈ L)
      (originalCobleAffineConductor_comap K)).mp hmem
  have hx : (f.comp q) i ∈ J.map (f.comp q) := Ideal.mem_map_of_mem _ hiJ
  change J.map (f.comp q) = Ideal.span {(f.comp q) t.val} at hp
  rw [hp] at hx
  have hm : f u ∈ Ideal.span {f a} := (congrArg (fun x : AffineImageRing K =>
    f x ∈ Ideal.span {f a}) hi).mp hx
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp hm
  obtain ⟨v,hv⟩ := (originalCobleAffineConductor_mem_iff K u).mp hu b
  apply Ideal.mem_span_singleton'.mpr
  have hmul : f (u^2) = f (v * a) := by
    calc
      f (u^2) = (f u)^2 := map_pow f u 2
      _ = (f u) * (b * f a) := (pow_two _).trans (congrArg (fun z => f u*z) hb.symm)
      _ = f v * f a := (mul_assoc _ _ _).symm.trans (congrArg (fun z => z*f a) hv.symm)
      _ = f (v * a) := (map_mul f v a).symm
  exact ⟨v,actualImageFactorRing_injective K hmul.symm⟩

theorem originalCobleConductorPuncture_preimage
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
    (hp : let F := (actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K)
      (OriginalCobleOldCoordinateCenter K).map F = Ideal.span {F t.val}) :
    (originalY0SpecInclusion K) ⁻¹ᵁ originalCobleCurvePuncturedOpen K =
      PrimeSpectrum.basicOpen (originalCobleAffinePlaneQuotient K t.val) := by
  let A := AffineImageRing K
  let B := SrcA K
  let g := originalY0SpecInclusion K
  let c := literalSexticOriginalQuotientToPlane K
  let I := originalCobleAffineConductor K
  let a := originalCobleAffinePlaneQuotient K t.val
  let _ : IsClosedImmersion c := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  let _ : Module.Finite A B := actualImageFactorRing_finite K
  let _ : Module.Finite A (OriginalANormalizationCokernelR K) := inferInstanceAs
    (Module.Finite A (SrcA K ⧸ originalANormalizationRangeR K))
  have ha : a ∈ I := by
    change t.val ∈ (originalCobleAffineConductor K).comap (originalCobleAffinePlaneQuotient K)
    rw [originalCobleAffineConductor_comap K]
    exact t.property.1
  have hOne (p : PrimeSpectrum A) : p ∈ Set.range (imagePoint K) ↔ a ∈ p.asIdeal := by
    have hSupp : p ∈ Set.range (imagePoint K) ↔ I ≤ p.asIdeal :=
      (Iff.of_eq (congrArg (fun S : Set (PrimeSpectrum A) => p ∈ S)
        (originalANormalizationSupport K))).symm.trans Module.mem_support_iff_of_finite
    refine hSupp.trans ⟨fun h => h ha, ?_⟩
    intro ha' x hx
    have hs : x^2 ∈ Ideal.span {a} := originalCobleConductorGenerator_sq_mem_span K t hp hx
    have hl : Ideal.span {a} ≤ p.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr ha'
    exact p.isPrime.mem_of_pow_mem 2 (hl hs)
  apply Opens.ext
  ext p
  let x : PrimeSpectrum A := p
  change c (g p) ∈ originalCobleMarkedPlaneComplement K ↔ x ∈ PrimeSpectrum.basicOpen a
  rw [originalCobleMarkedPlaneComplement_mem,PrimeSpectrum.mem_basicOpen]
  have hcuts : (∀ i, c (g p) ≠ c (originalY0MarkedPoint K i)) ↔
      x ∉ Set.range (imagePoint K) := by
    constructor
    · intro h ⟨i,hi⟩
      exact h i (congrArg (fun z : PrimeSpectrum A =>
        c (g (z : Spec (CommRingCat.of A)))) hi.symm)
    · intro h i hi
      exact h ⟨i,(g.isOpenEmbedding.injective (c.isClosedEmbedding.injective hi)).symm⟩
  exact hcuts.trans ⟨fun h hx => h ((hOne x).mpr hx), fun h hx => h ((hOne x).mp hx)⟩

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleNormalization_awayMap_bijective_at_conductor
    (a : AffineImageRing K) (ha : a ∈ originalCobleAffineConductor K) :
    Function.Bijective (Localization.awayMap (actualImageFactorRing K) a) := by
  let f := actualImageFactorRing K
  refine ⟨Localization.awayMap_injective_iff.mpr ?_, Localization.awayMap_surjective_iff.mpr ?_⟩
  · intro z hz
    have hz₀ : z = 0 := actualImageFactorRing_injective K (hz.trans (map_zero f).symm)
    exact ⟨0, by rw [pow_zero,one_mul,hz₀]⟩
  · intro b
    obtain ⟨z,hz⟩ := (originalCobleAffineConductor_mem_iff K a).mp ha b
    exact ⟨z,1,by simpa only [pow_one] using hz⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
