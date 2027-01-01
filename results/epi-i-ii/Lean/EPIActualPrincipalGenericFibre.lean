import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing

/-! A principal open is the exact base change to the localization
of its actual affine coefficient ring. For a power-series DVR, the
actual fraction field is the localization at X. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace EPI.ActualPrincipalGenericFibre
universe u

theorem powerSeries_away_X_isFractionRing (K : Type u) [Field K] :
    IsFractionRing (PowerSeries K) (Localization.Away (PowerSeries.X : PowerSeries K)) := by
  let x : PowerSeries K := PowerSeries.X
  refine IsLocalization.of_le_of_exists_dvd (Submonoid.powers x)
    (nonZeroDivisors (PowerSeries K)) (powers_le_nonZeroDivisors_of_noZeroDivisors PowerSeries.X_ne_zero) ?_
  intro r hr
  have hr₀ : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
  let u : (PowerSeries K)ˣ := PowerSeries.Unit_of_divided_by_X_pow_order r
  have h : x ^ r.order.toNat * (u : PowerSeries K) = r :=
    (congrArg (fun w => x ^ r.order.toNat * w)
      (PowerSeries.Unit_of_divided_by_X_pow_order_nonzero hr₀)).trans
      (PowerSeries.X_pow_order_mul_divXPowOrder (f := r))
  exact ⟨x ^ r.order.toNat,⟨r.order.toNat,rfl⟩,⟨↑u⁻¹,
    (by simp only [mul_assoc,Units.mul_inv,mul_one] :
      x ^ r.order.toNat = (x ^ r.order.toNat * (u : PowerSeries K)) * ↑u⁻¹).trans
        (congrArg (fun w : PowerSeries K => w * ↑u⁻¹) h)⟩⟩

theorem powerSeries_fractionRing_isAway_X (K : Type u) [Field K] :
    IsLocalization.Away (PowerSeries.X : PowerSeries K) (FractionRing (PowerSeries K)) := by
  let R := PowerSeries K
  let x : R := PowerSeries.X
  let _ : IsFractionRing R (Localization.Away x) := powerSeries_away_X_isFractionRing K
  let e : Localization.Away x ≃ₐ[R] FractionRing R :=
    IsLocalization.algEquiv (nonZeroDivisors R) (Localization.Away x) (FractionRing R)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers x) e

theorem basicOpen_isPullback_SpecMap_isAway {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of R))
    (r : R) [IsLocalization.Away r S] :
    let s := p.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
    ∃ q : (Y.basicOpen s).toScheme ⟶ Spec (CommRingCat.of S),
      IsPullback q (Y.basicOpen s).ι (Spec.map (CommRingCat.ofHom (algebraMap R S))) p := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let c : Γ(Spec (CommRingCat.of R),⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv r
  let D := Y.basicOpen (p.appTop c)
  let _ : IsOpenImmersion a := IsOpenImmersion.of_isLocalization r
  let _ : IsOpenImmersion D.ι := inferInstanceAs (IsOpenImmersion D.ι)
  have ha : a.opensRange = (show (Spec (CommRingCat.of R)).Opens from PrimeSpectrum.basicOpen r) := by
    apply SetLike.coe_injective
    change Set.range (PrimeSpectrum.comap (algebraMap R S)) = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))
    exact PrimeSpectrum.localization_away_comap_range S r
  have hD : p ⁻¹ᵁ a.opensRange = D :=
    (congrArg (fun V : (Spec (CommRingCat.of R)).Opens => p ⁻¹ᵁ V)
      (ha.trans (basicOpen_eq_of_affine (R := CommRingCat.of R) r).symm)).trans
      (Scheme.preimage_basicOpen_top p c)
  have hIn : Set.range (D.ι ≫ p) ⊆ Set.range a := by
    rintro _ ⟨x,rfl⟩
    have hx : D.ι x ∈ D := x.property
    have hx' : D.ι x ∈ p ⁻¹ᵁ a.opensRange := hD.symm ▸ hx
    have h := (Scheme.Hom.mem_preimage p).mp hx'
    exact Scheme.Hom.mem_opensRange.mp
      ((congrArg (fun y => y ∈ a.opensRange) (Scheme.Hom.comp_apply D.ι p x)).mpr h)
  let q := IsOpenImmersion.lift a (D.ι ≫ p) hIn
  exact ⟨q,IsOpenImmersion.isPullback q D.ι a p
    (IsOpenImmersion.lift_fac a (D.ι ≫ p) hIn).symm (hD.trans D.opensRange_ι.symm)⟩

end EPI.ActualPrincipalGenericFibre
