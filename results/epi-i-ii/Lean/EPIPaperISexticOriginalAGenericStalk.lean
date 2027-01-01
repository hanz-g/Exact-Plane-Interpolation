import EPIPaperISexticOriginalAFactorFraction
import EPIPaperISexticOriginalAChartGenericComparison

/-! The fraction map agrees with the stalk map for the affine morphism at the zero prime of the
source A chart. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

local instance originalAZeroLocalization_sourceDomain : IsDomain (SrcA K) :=
  Function.Injective.isDomain (literalRatPointSource K) (literalRatPointSource_injective K)

abbrev literalOriginalAImageZero : PrimeSpectrum (AffineImageRing K) :=
  (literalOriginalSourceAZero K).comap (actualImageFactorRing K)

theorem literalOriginalAImageZero_asIdeal :
    (literalOriginalAImageZero K).asIdeal = ⊥ := by
  change Ideal.comap (actualImageFactorRing K) (⊥ : Ideal (SrcA K)) = ⊥
  exact (RingHom.ker_eq_comap_bot (actualImageFactorRing K)).symm.trans
    ((RingHom.injective_iff_ker_eq_bot (actualImageFactorRing K)).mp
      (actualImageFactorRing_injective K))

private theorem isFractionRing_at_zero {R : Type u} [CommRing R] [IsDomain R]
    (p : PrimeSpectrum R) (hp : p.asIdeal = ⊥) :
    IsFractionRing R (Localization.AtPrime p.asIdeal) := by
  have h : p.asIdeal.primeCompl = nonZeroDivisors R := by
    ext a
    change a ∉ p.asIdeal ↔ a ∈ nonZeroDivisors R
    rw [hp, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
  change IsLocalization (nonZeroDivisors R) (Localization.AtPrime p.asIdeal)
  rw [← h]
  infer_instance

local instance originalAZeroLocalization_sourcePrime :
    (literalOriginalSourceAZero K).asIdeal.IsPrime :=
  (literalOriginalSourceAZero K).isPrime

local instance originalAZeroLocalization_imagePrime :
    (literalOriginalAImageZero K).asIdeal.IsPrime :=
  (literalOriginalAImageZero K).isPrime

abbrev literalOriginalAZeroLocalMap :
    Localization.AtPrime (literalOriginalAImageZero K).asIdeal →+*
      Localization.AtPrime (literalOriginalSourceAZero K).asIdeal :=
  Localization.localRingHom (literalOriginalAImageZero K).asIdeal
    (literalOriginalSourceAZero K).asIdeal (actualImageFactorRing K) rfl

theorem literalOriginalAZeroLocalMap_bijective [CharZero K] :
    Function.Bijective (literalOriginalAZeroLocalMap K) := by
  let A := AffineImageRing K
  let B := SrcA K
  let q : PrimeSpectrum A := literalOriginalAImageZero K
  let p : PrimeSpectrum B := literalOriginalSourceAZero K
  let A₀ := Localization.AtPrime q.asIdeal
  let B₀ := Localization.AtPrime p.asIdeal
  let _ : IsFractionRing A A₀ := isFractionRing_at_zero q (literalOriginalAImageZero_asIdeal K)
  let _ : IsFractionRing B B₀ := isFractionRing_at_zero p rfl
  let uA : FractionRing A ≃ₐ[A] A₀ := FractionRing.algEquiv A A₀
  let uB : FractionRing B ≃ₐ[B] B₀ := FractionRing.algEquiv B B₀
  let φ : FractionRing A →+* FractionRing B := literalOriginalAActualFractionMap K
  let m : A₀ →+* B₀ := (uB.toRingEquiv.toRingHom.comp φ).comp uA.symm.toRingEquiv.toRingHom
  have hm : literalOriginalAZeroLocalMap K = m := by
    apply Localization.localRingHom_unique
    intro a
    change uB (φ (uA.symm (algebraMap A A₀ a))) =
      algebraMap B B₀ (actualImageFactorRing K a)
    rw [uA.symm.commutes a]
    have ha : φ (algebraMap A (FractionRing A) a) =
        algebraMap B (FractionRing B) (actualImageFactorRing K a) :=
      literalOriginalAActualFractionMap_algebraMap K a
    rw [ha]
    exact uB.commutes (actualImageFactorRing K a)
  rw [hm]
  exact uB.bijective.comp ((literalOriginalAActualFractionMap_bijective K).comp uA.symm.bijective)

theorem literalOriginalAZeroSpec_stalkMap_isIso [CharZero K] :
    IsIso ((Spec.map (CommRingCat.ofHom (actualImageFactorRing K))).stalkMap
      (literalOriginalSourceAZero K)) := by
  let A : CommRingCat.{u} := CommRingCat.of (AffineImageRing K)
  let B : CommRingCat.{u} := CommRingCat.of (SrcA K)
  let f : A ⟶ B := CommRingCat.ofHom (actualImageFactorRing K)
  let p : PrimeSpectrum B := literalOriginalSourceAZero K
  let q : PrimeSpectrum A := p.comap f.hom
  let g : CommRingCat.of (Localization.AtPrime q.asIdeal) ⟶
      CommRingCat.of (Localization.AtPrime p.asIdeal) :=
    CommRingCat.ofHom (Localization.localRingHom q.asIdeal p.asIdeal f.hom rfl)
  have hbij : Function.Bijective g := by
    change Function.Bijective (literalOriginalAZeroLocalMap K)
    exact literalOriginalAZeroLocalMap_bijective K
  let _ : IsIso g := (ConcreteCategory.isIso_iff_bijective (C := CommRingCat) g).mpr hbij
  have hg : IsIso ((Spec.stalkIso A q).hom ≫ g ≫ (Spec.stalkIso B p).inv) :=
    inferInstance
  have h : (Spec.stalkIso A q).hom ≫ g ≫ (Spec.stalkIso B p).inv =
      (Spec.map f).stalkMap p :=
    Scheme.localRingHom_comp_stalkIso f p
  exact (congrArg (fun a => IsIso a) h).mp hg

end EPIPaperISexticProj
