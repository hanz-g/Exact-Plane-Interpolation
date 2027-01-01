import EPIActualPrincipalGenericFibre
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! A proper native scheme over the power series trait whose actual closed and Laurent fibres are points is finite. The proof covers the trait by the two literal Spec maps and uses their pullback carrier ranges. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K]

private theorem fibre_subsingleton_of_point_pullback
    {X Y Z P : Scheme.{u}} (f : X ⟶ Y) (k : Z ⟶ Y)
    (a : P ⟶ X) (b : P ⟶ Z) (H : IsPullback a b f k)
    [Subsingleton Z] [IsIso b] (s : Z) :
    (f ⁻¹' {k s}).Subsingleton := by
  have : Subsingleton P := ⟨fun x y => b.isClosedEmbedding.injective (Subsingleton.elim _ _)⟩
  have hPB : Subsingleton (↑(pullback f k : Scheme.{u})) :=
    ⟨fun x y => H.isoPullback.inv.isClosedEmbedding.injective
      (Subsingleton.elim (H.isoPullback.inv x) (H.isoPullback.inv y))⟩
  intro x hx y hy
  have hx' : x ∈ Set.range (pullback.fst f k) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨s,(show f x = k s from hx).symm⟩
  have hy' : y ∈ Set.range (pullback.fst f k) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨s,(show f y = k s from hy).symm⟩
  obtain ⟨x',rfl⟩ := hx'
  obtain ⟨y',rfl⟩ := hy'
  exact congrArg (fun z : ↑(pullback f k : Scheme.{u}) => pullback.fst f k z) (hPB.elim x' y')

theorem actual_powerSeries_proper_two_fibre_finite
    {Z Z₀ Zη : Scheme.{u}} (f : Z ⟶ Spec (.of (PowerSeries K)))
    (a₀ : Z₀ ⟶ Z) (r₀ : Z₀ ⟶ Spec (.of K))
    (aη : Zη ⟶ Z) (rη : Zη ⟶ Spec (.of (FractionRing (PowerSeries K))))
    (H₀ : IsPullback a₀ r₀ f (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (Hη : IsPullback aη rη f (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))))))
    [IsProper f] [IsIso r₀] [IsIso rη] : IsFinite f := by
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  let k := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))))
  have : IsLocalization.Away (PowerSeries.X : PowerSeries K) (FractionRing (PowerSeries K)) :=
    EPI.ActualPrincipalGenericFibre.powerSeries_fractionRing_isAway_X K
  have hCover (s : Spec (.of (PowerSeries K))) : s ∈ Set.range c ∨ s ∈ Set.range k := by
    by_cases h : PowerSeries.X ∈ s.asIdeal
    · left
      change s ∈ Set.range (PrimeSpectrum.comap (PowerSeries.constantCoeff (R:=K)))
      rw [range_comap_of_surjective K _ PowerSeries.constantCoeff_surj,
        PowerSeries.ker_coeff_eq_max_ideal,PowerSeries.maximalIdeal_eq_span_X]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    · right
      change s ∈ Set.range (PrimeSpectrum.comap (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))))
      rw [PrimeSpectrum.localization_away_comap_range (FractionRing (PowerSeries K)) PowerSeries.X]
      exact h
  have : LocallyQuasiFinite f := (locallyQuasiFinite_iff_isDiscrete_preimage_singleton).mpr fun s => by
    rcases hCover s with hs | hs
    · obtain ⟨x,rfl⟩ := hs
      exact (fibre_subsingleton_of_point_pullback f c a₀ r₀ H₀ x).isDiscrete
    · obtain ⟨x,rfl⟩ := hs
      exact (fibre_subsingleton_of_point_pullback f k aη rη Hη x).isDiscrete
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end
end EPI.Incidence.Coble.ActualSecondGeometry
