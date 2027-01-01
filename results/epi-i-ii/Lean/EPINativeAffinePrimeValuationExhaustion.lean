import EPINativeAffinePrimePolynomialValuation
import Mathlib.RingTheory.Ideal.UFD
import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint

/-! Conversely, every actual codimension-one point of the spectrum
of a Noetherian UFD is the prime of an irreducible polynomial.
The actual native order at the supplied point, not at a newly
chosen prime, is one on the generator and zero on every polynomial
not divisible by it. -/
namespace EPI.NativeAffinePrimeValuationExhaustion
open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry EPI.NativeAffinePrimePolynomialValuation
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]

theorem actual_native_affine_prime_valuation_exhaustion
    (η : CodimensionOnePoint (Spec (CommRingCat.of R))) :
    ∃ p : R, Irreducible p ∧
      (show PrimeSpectrum R from (η : Spec (CommRingCat.of R))).asIdeal = Ideal.span {p} ∧
      (Spec (CommRingCat.of R)).ord (algebraMap R (Spec (CommRingCat.of R)).functionField p) η = 1 ∧
      (∀ f : R, ¬ p ∣ f →
        (Spec (CommRingCat.of R)).ord (algebraMap R (Spec (CommRingCat.of R)).functionField f) η = 0) := by
  let A := Spec (CommRingCat.of R)
  let x : ↥(Spec (CommRingCat.of R)) := (η : A)
  let _ : x.asIdeal.IsPrime := x.isPrime
  have hx : x.asIdeal.height = 1 :=
    (idealHeight_eq_coheight (CommRingCat.of R) x).trans η.property
  obtain ⟨p,hp⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hx
  have hp₀ : p ≠ 0 := by
    intro h
    apply Ideal.ne_bot_of_height_eq_one hx
    rw [hp,h,Ideal.span_singleton_eq_bot]
  have hpSpan : (show Ideal R from x.asIdeal) = Ideal.span {p} := hp
  have hpPrime : (Ideal.span {p} : Ideal R).IsPrime :=
    Eq.mp (congrArg (fun I : Ideal R => I.IsPrime) hpSpan)
      (show (show Ideal R from x.asIdeal).IsPrime from x.isPrime)
  have hi : Irreducible p := ((Ideal.span_singleton_prime hp₀).mp hpPrime).irreducible
  obtain ⟨η',hη',hOrd,hOther⟩ := actual_affine_prime_factor_valuation p hi
  have hxEq : (show PrimeSpectrum R from (η' : A)) = (show PrimeSpectrum R from x) :=
    PrimeSpectrum.ext (hη'.trans hpSpan.symm)
  have he : η' = η := Subtype.ext hxEq
  exact ⟨p,hi,hpSpan,he ▸ hOrd,he ▸ hOther⟩

end
end EPI.NativeAffinePrimeValuationExhaustion
